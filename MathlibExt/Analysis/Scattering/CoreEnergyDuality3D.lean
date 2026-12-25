/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FaceNormalBound3D
public import MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D

/-!
# The core energy of a face input is `O(‖g‖²_{L¹})` (AH106a adjacent faces, piece P4b)

Let `γ = s²` be a conductivity whose root `s` is the affine function `a + l · x` in the layer
`{R ≤ ‖x‖_∞}` of the box (`AffineLayer L R m A γ s a l`; the core `{‖x‖_∞ < R}` is arbitrary).
For a separable input `g = χ(x_j) η₁ η₂` on a face `x_j = L/2` (`χ = 1` on the face, `0` below
`(R₀ + L/2)/2` with `R ≤ R₀`), the `γ`-harmonic lift `u_g` has core energy

  `E_core(u_g) ≤ (k · ∫_F |η₁ η₂|)²`,

with `k` depending only on `L, R₀, A, c`. Together with `abs_remainder_le_core_energy` (piece
P4a) this bounds the interior remainder of two conductivities with the same affine layer by
`(C - c) k² ‖g‖_{L¹(F_D)} ‖h‖_{L¹(F_N)}`, for patches on any two faces.

## Route (duality)

* `W := 1_core ∇u_g ∈ L²` and the dual solution `z ∈ H¹₀` of `B_γ(z, f) = ⟪W, ∇f⟫` (Lax–Milgram);
  `‖∇z‖ ≤ ‖W‖ / c`.
* `‖W‖² = ⟪W, ∇(u_g - g)⟫ = B_γ(z, u_g - g) = -B_γ(g, z)` (`g` vanishes on the core, `u_g`
  harmonic).
* In the layer, `B_γ(g, z) = B₁(s z, s g)` (`bilin_mul_layer`, boundary forms vanish because
  `z ∈ H¹₀`), and `ζ = s z ∈ H¹₀` is harmonic against every test vanishing on the core.
* On the front face, `s g = (a + l · x) χ η₁ η₂` is a sum of four separable tests, and
  `FaceNormalBound3D.abs_pairing_sep_le_norm` bounds each pairing by `K ‖ζ‖_{L²} ∫ |η₁ η₂|`; other
  faces by the cube symmetry `faceIso j true`. Then `‖ζ‖_{L²} ≤ A ‖z‖_{L²}`, Poincaré, and divide by
  `‖W‖`.

## Results

* `coreEnergy_le_of_pairing_bound`: the duality step, for any input vanishing on the core.
* `abs_pairing_affine_sep_le`: the front-face pairing bound for an affine multiple of a separable
  test.
* `sqrt_coreEnergy_le_face`, `coreEnergy_le_face`: the bound for a separable input on the face
  `x_j = L/2`, any `j`.
* `abs_remainder_le_L1_faces`: `|D_γ(g, h) - D_{γ₀}(g, h)| ≤ (C - c) (k ∫|η₁ʰ η₂ʰ|) (k ∫|η₁ᵍ η₂ᵍ|)`
  for `γ, γ₀` with the same affine layer, `g` on face `j_D`, `h` on face `j_N`.

## What is not claimed

* Only separable inputs `χ η₁ η₂` (and their images on other faces). A general input would need a
  general-test face Green formula; piece P6 only uses products.
* Only the faces `x_j = +L/2` (`faceIso j true`). The faces `x_j = -L/2` are the same argument with
  `faceIso j false`, not written out.
* The constant is explicit but not optimised.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.CoreEnergyDuality3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff RealInnerProductSpace
open _root_.InnerProductSpace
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
open MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D
open MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D
open MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D
open MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D
open MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D hiding b3
open MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D
open MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D
open MathlibExt.Analysis.Scattering.AffineLayerFullData3D
open MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D
open MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D
open MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D
open MathlibExt.Analysis.Scattering.FaceNormalBound3D

/-! ## Functions vanishing on the core -/

theorem isOpen_core (R : ℝ) : IsOpen (core R) :=
  isOpen_lt continuous_supNorm3 continuous_const

theorem gradVec_eq_zero_of_eventuallyEq {φ : R3 → ℝ} {x : R3} (h : φ =ᶠ[𝓝 x] fun _ => 0)
    (j : Fin 3) : gradVec φ x j = 0 := by
  simp [gradVec, h.fderiv_eq]

theorem eventuallyEq_zero_of_core {R : ℝ} {φ : R3 → ℝ} (h0 : ∀ x, supNorm3 x < R → φ x = 0)
    {x : R3} (hx : supNorm3 x < R) : φ =ᶠ[𝓝 x] fun _ => 0 :=
  Filter.mem_of_superset ((isOpen_core R).mem_nhds hx) fun y hy => h0 y hy

theorem layerSupported_embH1 {L R : ℝ} (hL : 0 < L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (h0 : ∀ x, supNorm3 x < R → φ x = 0) : LayerSupported R (embH1 L hL φ hφ) := by
  filter_upwards [h1c_embH1_ae hL hφ] with x hx hxR k
  cases k using Fin.cases with
  | zero => rw [hx.1, h0 x hxR]
  | succ j => rw [hx.2 j, gradVec_eq_zero_of_eventuallyEq (eventuallyEq_zero_of_core h0 hxR) j]

theorem layerSupported_h1MulSmooth {L R : ℝ} {a : R3 → ℝ} (ha : ContDiff ℝ 2 a) {f : H1Box3 L}
    (hf : LayerSupported R f) : LayerSupported R (h1MulSmooth L ha f) := by
  filter_upwards [h1c_h1MulSmooth_ae L ha f, hf] with x hx hfx hxR k
  cases k using Fin.cases with
  | zero => rw [hx.1, hfx hxR 0, mul_zero]
  | succ j => rw [hx.2 j, hfx hxR 0, hfx hxR j.succ]; ring

/-- `s⁻¹ (s f) = f` in `H¹`. -/
theorem h1MulSmooth_inv_mul {L : ℝ} {s : R3 → ℝ} (hs : ContDiff ℝ 2 s) (h0 : ∀ x, s x ≠ 0)
    (f : H1Box3 L) :
    h1MulSmooth L (hs.inv h0) (h1MulSmooth L hs f) = f := by
  refine h1_ext ?_
  filter_upwards [h1c_h1MulSmooth_ae L (hs.inv h0) (h1MulSmooth L hs f),
    h1c_h1MulSmooth_ae L hs f] with x h1 h2
  have hx := h0 x
  refine ⟨?_, fun j => ?_⟩
  · rw [h1.1, h2.1, Pi.inv_apply]; field_simp
  · rw [h1.2 j, h2.2 j, h2.1, Pi.inv_def, gradVec_inv hs h0]
    field_simp
    ring

/-- `ζ` is weakly harmonic against every test vanishing on the core `{‖x‖_∞ < R}`. -/
def HarmOffCore (L R : ℝ) (hL : 0 < L) (ζ : H1Box3 L) : Prop :=
  ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
    (∀ x, supNorm3 x < R → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) ζ (embH1 L hL φ (hφ.of_le (by norm_num))) = 0

/-! ## The core part of a gradient -/

section CoreGrad

variable {L : ℝ}

theorem h1GradLp_apply_ae (u : H1Box3 L) :
    ∀ᵐ x ∂(μBox3 L), ∀ i : Fin 3, (h1GradLp L u x : EuclideanSpace ℝ (Fin 3)) i =
      h1c u i.succ x := by
  filter_upwards [gradProjCLM.coeFn_compLp u.1] with x hx i
  change (gradProjCLM.compLp u.1) x i = _
  rw [hx]
  simp [gradProjCLM]

/-- `1_core ∇u` as an element of `L²`. -/
def coreGrad (R : ℝ) (u : H1Box3 L) : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L) :=
  ((Lp.memLp (h1GradLp L u)).indicator (measurableSet_core R).nullMeasurableSet).toLp _

theorem coreGrad_ae (R : ℝ) (u : H1Box3 L) :
    coreGrad R u =ᵐ[μBox3 L] (core R).indicator (h1GradLp L u) :=
  MemLp.coeFn_toLp _

/-- `⟪1_core ∇u, ∇f⟫ = ∫_core ∇u · ∇f`. -/
theorem inner_coreGrad (R : ℝ) (u f : H1Box3 L) :
    ⟪coreGrad R u, h1GradLp L f⟫ = ∫ x, (core R).indicator
      (fun x => ∑ j : Fin 3, h1c u j.succ x * h1c f j.succ x) x ∂(μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coreGrad_ae R u, h1GradLp_apply_ae u, h1GradLp_apply_ae f] with x h1 h2 h3
  rw [h1]
  by_cases hx : x ∈ core R
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h2 j, h3 j]
    simp [mul_comm]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    simp

theorem inner_coreGrad_self (R : ℝ) (u : H1Box3 L) :
    ⟪coreGrad R u, h1GradLp L u⟫ = coreEnergy R u := by
  rw [inner_coreGrad]
  unfold coreEnergy
  simp only [sq]

theorem inner_coreGrad_eq_zero (R : ℝ) (u : H1Box3 L) {f : H1Box3 L} (hf : LayerSupported R f) :
    ⟪coreGrad R u, h1GradLp L f⟫ = 0 := by
  rw [inner_coreGrad]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf] with x hx
  by_cases hxc : x ∈ core R
  · rw [Set.indicator_of_mem hxc]
    simp [hx hxc]
  · rw [Set.indicator_of_notMem hxc]; rfl

theorem norm_coreGrad_sq (R : ℝ) (u : H1Box3 L) : ‖coreGrad R u‖ ^ 2 = coreEnergy R u := by
  rw [← real_inner_self_eq_norm_sq, ← inner_coreGrad_self R u, MeasureTheory.L2.inner_def,
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coreGrad_ae R u] with x h1
  rw [h1]
  by_cases hx : x ∈ core R
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]; simp

end CoreGrad

/-! ## The dual solution -/

section Dual

variable {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {γ : R3 → ℝ} (hγ : Continuous γ)
  (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C)

/-- `B_γ` as a continuous bilinear map on `H¹₀`. -/
def dualBilinCLM : H10Box3 L hL →L[ℝ] H10Box3 L hL →L[ℝ] ℝ := by
  have hA := continuous_isoMat3 hγ
  have hE := isAnisoElliptic_isoMat3 hb
  have hCnn : 0 ≤ C := (hc.trans_le ((hb 0).1.trans (hb 0).2)).le
  let B_lin : H10Box3 L hL →ₗ[ℝ] H10Box3 L hL →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => h1AnisoBilin L (isoMat3 γ) u.1 v.1
          map_add' := fun v₁ v₂ => h1AnisoBilin_add_right hc hA hE u.1 v₁.1 v₂.1
          map_smul' := fun r v => h1AnisoBilin_smul_right hc hA hE r u.1 v.1 }
      map_add' := fun u₁ u₂ => by
        ext v; exact h1AnisoBilin_add_left hc hA hE u₁.1 u₂.1 v.1
      map_smul' := fun r u => by
        ext v; exact h1AnisoBilin_smul_left hc hA hE r u.1 v.1 }
  refine LinearMap.mkContinuous₂ B_lin C fun u v => ?_
  change |h1AnisoBilin L (isoMat3 γ) u.1 v.1| ≤ C * ‖u.1‖ * ‖v.1‖
  exact (abs_h1AnisoBilin_le hc hA hE u.1 v.1).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_grad_le_norm u.1) hCnn) (sqrt_grad_le_norm v.1)
      (Real.sqrt_nonneg _) (mul_nonneg hCnn (norm_nonneg u.1)))

theorem dualBilinCLM_apply (u v : H10Box3 L hL) :
    dualBilinCLM hL hc hγ hb u v = h1AnisoBilin L (isoMat3 γ) u.1 v.1 := rfl

/-- `f ↦ ⟪W, ∇f⟫` on `H¹₀`. -/
def dualRhs (W : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L)) : StrongDual ℝ (H10Box3 L hL) :=
  (innerSL ℝ W).comp ((h1GradLp L).comp (H10Box3 L hL).subtypeL)

theorem dualRhs_apply (W : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L)) (v : H10Box3 L hL) :
    dualRhs hL W v = ⟪W, h1GradLp L v.1⟫ := rfl

set_option maxHeartbeats 1000000 in
-- elaborating the Lax–Milgram application unfolds the bilinear map on `H¹₀`
include hc hγ hb in
/-- **The dual solution (Lax–Milgram).** For every `W ∈ L²` there is `z ∈ H¹₀` with
`B_γ(z, f) = ⟪W, ∇f⟫` for all `f ∈ H¹₀`, and `c ‖∇z‖ ≤ ‖W‖`. -/
theorem exists_dual (W : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L)) :
    ∃ z ∈ H10Box3 L hL, (∀ f ∈ H10Box3 L hL,
      h1AnisoBilin L (isoMat3 γ) z f = ⟪W, h1GradLp L f⟫) ∧ c * ‖h1GradLp L z‖ ≤ ‖W‖ := by
  have hA := continuous_isoMat3 hγ
  have hE := isAnisoElliptic_isoMat3 hb
  have hCpos : 0 < C := hc.trans_le ((hb 0).1.trans (hb 0).2)
  let α : ℝ := c / (1 + L ^ 2 / 12)
  have hα : 0 < α := div_pos hc (by positivity)
  have hB_bd : ∀ u v : H10Box3 L hL, |dualBilinCLM hL hc hγ hb u v| ≤ C * ‖u‖ * ‖v‖ :=
    fun u v => by
      rw [dualBilinCLM_apply]
      change |h1AnisoBilin L (isoMat3 γ) u.1 v.1| ≤ C * ‖u.1‖ * ‖v.1‖
      exact (abs_h1AnisoBilin_le hc hA hE u.1 v.1).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_grad_le_norm u.1) hCpos.le)
          (sqrt_grad_le_norm v.1) (Real.sqrt_nonneg _) (mul_nonneg hCpos.le (norm_nonneg u.1)))
  have hB_coerc : ∀ u : H10Box3 L hL, α * ‖u‖ ^ 2 ≤ dualBilinCLM hL hc hγ hb u u := fun u => by
    rw [dualBilinCLM_apply]
    change α * ‖u.1‖ ^ 2 ≤ h1AnisoBilin L (isoMat3 γ) u.1 u.1
    have hp := h10_norm_sq_le_grad hL u.2
    have hell := h1AnisoBilin_ge_elliptic hc hA hE u.1
    have hpos : 0 < 1 + L ^ 2 / 12 := by positivity
    have hstep : α * ‖u.1‖ ^ 2 ≤ c * h1GradNormSq L u.1 := by
      dsimp only [α]
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith
    exact hstep.trans hell
  obtain ⟨z, hz, -⟩ := hilbert_lax_milgram_exists_unique hα hCpos
    (dualBilinCLM hL hc hγ hb) hB_bd hB_coerc (dualRhs hL W)
  have hsol : ∀ f ∈ H10Box3 L hL,
      h1AnisoBilin L (isoMat3 γ) z.1 f = ⟪W, h1GradLp L f⟫ := fun f hf => by
    have h := hz ⟨f, hf⟩
    rw [dualBilinCLM_apply, dualRhs_apply] at h
    exact h
  refine ⟨z.1, z.2, hsol, ?_⟩
  have hell := h1AnisoBilin_ge_elliptic hc hA hE z.1
  rw [hsol z.1 z.2] at hell
  have hcs : ⟪W, h1GradLp L z.1⟫ ≤ ‖W‖ * ‖h1GradLp L z.1‖ := real_inner_le_norm _ _
  unfold h1GradNormSq at hell
  set g := ‖h1GradLp L z.1‖
  have hg : 0 ≤ g := norm_nonneg _
  rcases hg.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · nlinarith

end Dual

/-! ## The duality step -/

section Duality

variable {L R m A c C : ℝ} (hL : 0 < L) (hc : 0 < c) (hm : 0 < m) {γ s : R3 → ℝ} {a : ℝ}
  {l : Fin 3 → ℝ} (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C)
  (hs : AffineLayer L R m A γ s a l)

include hm in
/-- `ζ = s z` is harmonic off the core when `z` is the dual solution. -/
theorem harmOffCore_mul_dual {W : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L)}
    (hW : ∀ f : H1Box3 L, LayerSupported R f → ⟪W, h1GradLp L f⟫ = 0)
    {z : H1Box3 L} (hz : z ∈ H10Box3 L hL)
    (hzsol : ∀ f ∈ H10Box3 L hL, h1AnisoBilin L (isoMat3 γ) z f = ⟪W, h1GradLp L f⟫) :
    HarmOffCore L R hL (h1MulSmooth L hs.contDiff z) := by
  intro φ hφ hφb h0
  have hF : LayerSupported R (embH1 L hL φ (hφ.of_le (by norm_num))) :=
    layerSupported_embH1 hL _ h0
  rw [bilin_mul_layer hm hs z hF, hzsol _ (h1MulSmooth_mem_H10 hL _ (embH1_mem_H10Box3 hL hφ hφb)),
    hW _ (layerSupported_h1MulSmooth _ hF), zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [bdryForm_comm, bdryForm_eq_zero hL j _ hz, mul_zero]

include hm in
/-- **The duality step.** If the input `G` vanishes on the core and the pairing of every
`ζ ∈ H¹₀` harmonic off the core with `s G` is at most `K ‖ζ‖_{L²}`, then
`√E_core(u_G) ≤ K A √(L²/12) / c`. -/
theorem sqrt_coreEnergy_le_of_pairing_bound {G : H1Box3 L} (hG : LayerSupported R G) {K : ℝ}
    (hK : 0 ≤ K)
    (hpair : ∀ ζ ∈ H10Box3 L hL, HarmOffCore L R hL ζ →
      |h1AnisoBilin L (fun _ => 1) ζ (h1MulSmooth L hs.contDiff G)| ≤ K * ‖h1ValLp L ζ‖) :
    √(coreEnergy R (weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ)
        (isAnisoElliptic_isoMat3 hb) G)) ≤ K * A * √(L ^ 2 / 12) / c := by
  have hAm : 0 < A := hm.trans_le ((hs.bnd 0).1.trans (hs.bnd 0).2)
  have hEll := isAnisoElliptic_isoMat3 hb
  have hAc := continuous_isoMat3 hγ
  set u := weakAnisoDirichletLift hL hc hAc hEll G
  set W := coreGrad R u
  have hW : ∀ f : H1Box3 L, LayerSupported R f → ⟪W, h1GradLp L f⟫ = 0 :=
    fun f hf => inner_coreGrad_eq_zero R u hf
  obtain ⟨z, hz, hzsol, hzgrad⟩ := exists_dual hL hc hγ hb W
  set ζ := h1MulSmooth L hs.contDiff z
  -- `‖W‖² = -B_γ(G, z)`
  have hE : ‖W‖ ^ 2 = -h1AnisoBilin L (isoMat3 γ) G z := by
    have h1 : ⟪W, h1GradLp L (u - G)⟫ = ‖W‖ ^ 2 := by
      rw [map_sub, inner_sub_right, hW G hG, sub_zero, inner_coreGrad_self, norm_coreGrad_sq]
    have h2 := hzsol (u - G) (weakAnisoDirichletLift_sub_mem hL hc hAc hEll G)
    rw [h1AnisoBilin_symm (fun x => (hEll x).1), h1AnisoBilin_sub_left hc hAc hEll,
      weakAnisoDirichletLift_harmonic hL hc hAc hEll G z hz, zero_sub, h1] at h2
    linarith
  -- `B_γ(G, z) = B₁(ζ, s G)`
  have hlayer : h1AnisoBilin L (isoMat3 γ) G z =
      h1AnisoBilin L (fun _ => 1) ζ (h1MulSmooth L hs.contDiff G) := by
    rw [bilin_mul_layer hm hs z (layerSupported_h1MulSmooth _ hG),
      h1MulSmooth_inv_mul hs.contDiff (hs.ne_zero hm), h1AnisoBilin_symm (fun x => (hEll x).1)]
    have : ∑ j, l j * bdryForm j z (h1MulSmooth L hs.contDiff G) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [bdryForm_comm, bdryForm_eq_zero hL j _ hz, mul_zero]
    rw [this, add_zero]
  have hζ := harmOffCore_mul_dual hL hm hs hW hz hzsol
  have hbound := hpair ζ (h1MulSmooth_mem_H10 hL _ hz) hζ
  -- `‖ζ‖_{L²} ≤ A ‖z‖_{L²} ≤ A √(L²/12) ‖∇z‖`
  have hζval : ‖h1ValLp L ζ‖ ≤ A * ‖h1ValLp L z‖ := by
    have hsq : h1ValNormSq L ζ ≤ A ^ 2 * h1ValNormSq L z := by
      rw [h1ValNormSq_eq_h1c, h1ValNormSq_eq_h1c, ← integral_const_mul]
      refine integral_mono_ae (integrable_sq_of_memLp (memLp_h1c L ζ 0))
        ((integrable_sq_of_memLp (memLp_h1c L z 0)).const_mul _) ?_
      filter_upwards [h1c_h1MulSmooth_ae L hs.contDiff z] with x hx
      rw [hx.1, mul_pow]
      have h1 := hs.bnd x
      have : s x ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (hm.le.trans h1.1) h1.2 2
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    unfold h1ValNormSq at hsq
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hAm.le,
      Real.sqrt_sq (norm_nonneg _)] at this
  have hzval : ‖h1ValLp L z‖ ≤ √(L ^ 2 / 12) * ‖h1GradLp L z‖ := by
    have hp := h10_poincare_ineq hL hz
    unfold h1ValNormSq h1GradNormSq at hp
    have := Real.sqrt_le_sqrt hp
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg _)] at this
  -- assemble: `‖W‖² ≤ K A √(L²/12) ‖W‖ / c`
  have hmain : ‖W‖ ^ 2 ≤ K * A * √(L ^ 2 / 12) / c * ‖W‖ := by
    have hgrad : ‖h1GradLp L z‖ ≤ ‖W‖ / c := by rw [le_div_iff₀ hc]; linarith
    calc ‖W‖ ^ 2 = -h1AnisoBilin L (isoMat3 γ) G z := hE
      _ ≤ |h1AnisoBilin L (fun _ => 1) ζ (h1MulSmooth L hs.contDiff G)| := by
          rw [hlayer]; exact neg_le_abs _
      _ ≤ K * (A * (√(L ^ 2 / 12) * (‖W‖ / c))) := by
          refine hbound.trans (mul_le_mul_of_nonneg_left (hζval.trans ?_) hK)
          refine mul_le_mul_of_nonneg_left (hzval.trans ?_) hAm.le
          exact mul_le_mul_of_nonneg_left hgrad (Real.sqrt_nonneg _)
      _ = _ := by ring
  rw [← norm_coreGrad_sq R u, Real.sqrt_sq (norm_nonneg _)]
  change ‖W‖ ≤ _
  rcases (norm_nonneg W).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have := hmain
    rw [sq] at this
    exact le_of_mul_le_mul_right this hpos

end Duality

/-! ## Affine multiples of separable tests on the front face -/

section Front

/-- The affine function `a + l · x`. -/
def affineFun (a : ℝ) (l : Fin 3 → ℝ) (x : R3) : ℝ := a + ∑ j, l j * x j

theorem contDiff_affineFun (a : ℝ) (l : Fin 3 → ℝ) : ContDiff ℝ ∞ (affineFun a l) := by
  unfold affineFun
  exact contDiff_const.add (ContDiff.sum fun j _ =>
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)

theorem gradVec_affineFun (a : ℝ) (l : Fin 3 → ℝ) (x : R3) (j : Fin 3) :
    gradVec (affineFun a l) x j = l j := by
  have e : affineFun a l = fun x => a + (∑ k, l k • (EuclideanSpace.proj (𝕜 := ℝ) k :
      R3 →L[ℝ] ℝ)) x := by
    funext x
    simp [affineFun]
  rw [e]
  unfold gradVec
  rw [fderiv_const_add, ContinuousLinearMap.fderiv]
  simp

/-- The `L¹` norm on the face of the separable input `η₁ ⊗ η₂`. -/
def faceL1 (L : ℝ) (η₁ η₂ : ℝ → ℝ) : ℝ :=
  ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2), |η₁ y.1 * η₂ y.2|

theorem faceL1_nonneg (L : ℝ) (η₁ η₂ : ℝ → ℝ) : 0 ≤ faceL1 L η₁ η₂ :=
  integral_nonneg fun _ => abs_nonneg _

theorem integrableOn_face {L : ℝ} {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2)) := by
  refine (hf.continuousOn.integrableOn_compact
    ((isCompact_Icc (a := -L / 2) (b := L / 2)).prod
      (isCompact_Icc (a := -L / 2) (b := L / 2)))).mono_set ?_
  exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self

/-- A coordinate weight costs at most `L/2`. -/
theorem faceL1_mul_coord_le {L : ℝ} {η₁ η₂ : ℝ → ℝ} (h₁ : Continuous η₁)
    (h₂ : Continuous η₂) :
    faceL1 L (fun t => t * η₁ t) η₂ ≤ L / 2 * faceL1 L η₁ η₂ ∧
      faceL1 L η₁ (fun t => t * η₂ t) ≤ L / 2 * faceL1 L η₁ η₂ := by
  have hS : MeasurableSet (Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2)) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  have hc : Continuous fun y : ℝ × ℝ => |η₁ y.1 * η₂ y.2| :=
    ((h₁.comp continuous_fst).mul (h₂.comp continuous_snd)).abs
  unfold faceL1
  rw [← integral_const_mul]
  constructor
  · refine setIntegral_mono_on (integrableOn_face (by fun_prop))
      ((integrableOn_face hc).const_mul _)
      hS fun y hy => ?_
    have hy1 : |y.1| ≤ L / 2 := abs_le.2 ⟨by linarith [hy.1.1], hy.1.2⟩
    rw [show y.1 * η₁ y.1 * η₂ y.2 = y.1 * (η₁ y.1 * η₂ y.2) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hy1 (abs_nonneg _)
  · refine setIntegral_mono_on (integrableOn_face (by fun_prop))
      ((integrableOn_face hc).const_mul _)
      hS fun y hy => ?_
    have hy2 : |y.2| ≤ L / 2 := abs_le.2 ⟨by linarith [hy.2.1], hy.2.2⟩
    rw [show η₁ y.1 * (y.2 * η₂ y.2) = y.2 * (η₁ y.1 * η₂ y.2) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hy2 (abs_nonneg _)

theorem h1c_add_ae {L : ℝ} (F G : H1Box3 L) :
    ∀ᵐ x ∂(μBox3 L), ∀ k : Fin 4, h1c (F + G) k x = h1c F k x + h1c G k x := by
  filter_upwards [Lp.coeFn_add F.1 G.1] with x hx k
  change ((F + G).1 x : EuclideanSpace ℝ (Fin 4)) k = _
  rw [Submodule.coe_add, hx]; rfl

theorem h1c_smul_ae {L : ℝ} (r : ℝ) (F : H1Box3 L) :
    ∀ᵐ x ∂(μBox3 L), ∀ k : Fin 4, h1c (r • F) k x = r * h1c F k x := by
  filter_upwards [Lp.coeFn_smul r F.1] with x hx k
  change ((r • F).1 x : EuclideanSpace ℝ (Fin 4)) k = _
  rw [Submodule.coe_smul, hx]; rfl

theorem gradVec_four {f₀ f₁ f₂ f₃ : R3 → ℝ} (h₀ : Differentiable ℝ f₀) (h₁ : Differentiable ℝ f₁)
    (h₂ : Differentiable ℝ f₂) (h₃ : Differentiable ℝ f₃) (r₀ r₂ r₃ : ℝ) (x : R3) (j : Fin 3) :
    gradVec (fun x => r₀ * f₀ x + f₁ x + (r₂ * f₂ x + r₃ * f₃ x)) x j =
      r₀ * gradVec f₀ x j + gradVec f₁ x j + (r₂ * gradVec f₂ x j + r₃ * gradVec f₃ x j) := by
  have d₀ := ((h₀ x).hasFDerivAt.const_mul r₀)
  have d₂ := ((h₂ x).hasFDerivAt.const_mul r₂)
  have d₃ := ((h₃ x).hasFDerivAt.const_mul r₃)
  have hd := (d₀.add (h₁ x).hasFDerivAt).add (d₂.add d₃)
  have e : (fun x => r₀ * f₀ x + f₁ x + (r₂ * f₂ x + r₃ * f₃ x)) =
      (fun y => r₀ * f₀ y) + f₁ + ((fun y => r₂ * f₂ y) + fun y => r₃ * f₃ y) := rfl
  unfold gradVec
  rw [e, hd.fderiv]
  simp [smul_eq_mul]

/-- `B₁(w, ·)` on a combination of four smooth functions. -/
theorem bilin_one_embH1_four {L : ℝ} (hL : 0 < L) (w : H1Box3 L) {f₀ f₁ f₂ f₃ : R3 → ℝ}
    (h₀ : ContDiff ℝ 1 f₀) (h₁ : ContDiff ℝ 1 f₁) (h₂ : ContDiff ℝ 1 f₂) (h₃ : ContDiff ℝ 1 f₃)
    (r₀ r₂ r₃ : ℝ) (h : ContDiff ℝ 1 fun x => r₀ * f₀ x + f₁ x + (r₂ * f₂ x + r₃ * f₃ x)) :
    h1AnisoBilin L (fun _ => 1) w
        (embH1 L hL (fun x => r₀ * f₀ x + f₁ x + (r₂ * f₂ x + r₃ * f₃ x)) h) =
      r₀ * h1AnisoBilin L (fun _ => 1) w (embH1 L hL f₀ h₀) +
        h1AnisoBilin L (fun _ => 1) w (embH1 L hL f₁ h₁) +
        (r₂ * h1AnisoBilin L (fun _ => 1) w (embH1 L hL f₂ h₂) +
          r₃ * h1AnisoBilin L (fun _ => 1) w (embH1 L hL f₃ h₃)) := by
  set E₀ := embH1 L hL f₀ h₀
  set E₁ := embH1 L hL f₁ h₁
  set E₂ := embH1 L hL f₂ h₂
  set E₃ := embH1 L hL f₃ h₃
  have hE : embH1 L hL (fun x => r₀ * f₀ x + f₁ x + (r₂ * f₂ x + r₃ * f₃ x)) h =
      r₀ • E₀ + E₁ + (r₂ • E₂ + r₃ • E₃) := by
    refine h1_ext ?_
    filter_upwards [h1c_add_ae (r₀ • E₀ + E₁) (r₂ • E₂ + r₃ • E₃), h1c_add_ae (r₀ • E₀) E₁,
      h1c_add_ae (r₂ • E₂) (r₃ • E₃), h1c_smul_ae r₀ E₀, h1c_smul_ae r₂ E₂, h1c_smul_ae r₃ E₃,
      h1c_embH1_ae hL h, h1c_embH1_ae hL h₀, h1c_embH1_ae hL h₁, h1c_embH1_ae hL h₂,
      h1c_embH1_ae hL h₃] with x a₁ a₂ a₃ s₀ s₂ s₃ e e₀ e₁ e₂ e₃
    refine ⟨?_, fun j => ?_⟩
    · rw [a₁, a₂, a₃, s₀, s₂, s₃, e.1, e₀.1, e₁.1, e₂.1, e₃.1]
    · rw [a₁, a₂, a₃, s₀, s₂, s₃, e.2 j, e₀.2 j, e₁.2 j, e₂.2 j, e₃.2 j,
        gradVec_four (h₀.differentiable (by norm_num)) (h₁.differentiable (by norm_num))
          (h₂.differentiable (by norm_num)) (h₃.differentiable (by norm_num))]
  have hA := continuous_isoMat3 (γ := fun _ : R3 => (1 : ℝ)) continuous_const
  have hEl := isAnisoElliptic_isoMat3 one_bounds
  rw [hE]
  simp only [← bilin_isoOne_eq, h1AnisoBilin_add_right one_pos hA hEl,
    h1AnisoBilin_smul_right one_pos hA hEl]

/-- The separable test `χ(x₀) η₁(x₁) η₂(x₂)`. -/
def sepTest (χ η₁ η₂ : ℝ → ℝ) (x : R3) : ℝ := χ (x 0) * η₁ (x 1) * η₂ (x 2)

theorem contDiff_sepTest {n : WithTop ℕ∞} {χ η₁ η₂ : ℝ → ℝ} (hχ : ContDiff ℝ n χ)
    (hη₁ : ContDiff ℝ n η₁) (hη₂ : ContDiff ℝ n η₂) : ContDiff ℝ n (sepTest χ η₁ η₂) :=
  ((hχ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
    (hη₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
    (hη₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)

/-- P4b-1 restated with `sepTest` and `faceL1`. -/
theorem abs_pairing_sepTest_le {L R₀ a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L)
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
    |h1AnisoBilin L (fun _ => 1) w (embH1 L hL (sepTest χ η₁ η₂)
        ((contDiff_sepTest hχ_cd hη₁ hη₂).of_le (by norm_num)))| ≤
      faceNormalConst L R₀ * (slabCoeffConst L R₀ * ‖h1ValLp L w‖) * faceL1 L η₁ η₂ :=
  abs_pairing_sep_le_norm hL hR₀_lo hR₀_hi ha₁ h1 hb₁ ha₂ h2 hb₂ hw hharm hχ_cd hη₁ hη₂
    hχ_zero hχ_one hη₁_0 hη₂_0

/-- **The front-face pairing bound for an affine multiple of a separable test.** -/
theorem abs_pairing_affine_sep_le {L R₀ a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L)
    (hR₀_lo : -L / 2 ≤ R₀) (hR₀_hi : R₀ < L / 2)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hharm : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      (∀ x : R3, x 0 ≤ R₀ → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0)
    {χ η₁ η₂ : ℝ → ℝ} (hχ_cd : ContDiff ℝ 2 χ) (hη₁ : ContDiff ℝ 2 η₁) (hη₂ : ContDiff ℝ 2 η₂)
    (hχ_zero : ∀ t, t ≤ (R₀ + L / 2) / 2 → χ t = 0) (hχ_one : χ (L / 2) = 1)
    (hη₁_0 : ∀ t, t ≤ a₁ ∨ b₁ ≤ t → η₁ t = 0) (hη₂_0 : ∀ t, t ≤ a₂ ∨ b₂ ≤ t → η₂ t = 0)
    (a : ℝ) (l : Fin 3 → ℝ) :
    |h1AnisoBilin L (fun _ => 1) w (embH1 L hL (fun x => affineFun a l x * sepTest χ η₁ η₂ x)
        ((contDiff_affineFun a l).of_le (by simp) |>.mul
          ((contDiff_sepTest hχ_cd hη₁ hη₂).of_le (by norm_num))))| ≤
      faceNormalConst L R₀ * (slabCoeffConst L R₀ * ‖h1ValLp L w‖) *
        (|a + l 0 * (L / 2) - 1| + 1 + (|l 1| + |l 2|) * (L / 2)) * faceL1 L η₁ η₂ := by
  set P := faceNormalConst L R₀ * (slabCoeffConst L R₀ * ‖h1ValLp L w‖)
  have hP : 0 ≤ P := mul_nonneg (faceNormalConst_nonneg hL hR₀_hi)
    (mul_nonneg (slabCoeffConst_nonneg hL hR₀_hi) (norm_nonneg _))
  set I := faceL1 L η₁ η₂
  -- the four factors
  set χ' : ℝ → ℝ := fun t => (1 + l 0 * (t - L / 2)) * χ t
  set ξ₁ : ℝ → ℝ := fun t => t * η₁ t
  set ξ₂ : ℝ → ℝ := fun t => t * η₂ t
  have hχ' : ContDiff ℝ 2 χ' := (contDiff_const.add (contDiff_const.mul
    (contDiff_id.sub contDiff_const))).mul hχ_cd
  have hξ₁ : ContDiff ℝ 2 ξ₁ := contDiff_id.mul hη₁
  have hξ₂ : ContDiff ℝ 2 ξ₂ := contDiff_id.mul hη₂
  have hχ'_zero : ∀ t, t ≤ (R₀ + L / 2) / 2 → χ' t = 0 := fun t ht => by
    simp [χ', hχ_zero t ht]
  have hχ'_one : χ' (L / 2) = 1 := by simp [χ', hχ_one]
  have hξ₁_0 : ∀ t, t ≤ a₁ ∨ b₁ ≤ t → ξ₁ t = 0 := fun t ht => by simp [ξ₁, hη₁_0 t ht]
  have hξ₂_0 : ∀ t, t ≤ a₂ ∨ b₂ ≤ t → ξ₂ t = 0 := fun t ht => by simp [ξ₂, hη₂_0 t ht]
  have c₀ := (contDiff_sepTest hχ_cd hη₁ hη₂).of_le (m := 1) (by norm_num)
  have c₁ := (contDiff_sepTest hχ' hη₁ hη₂).of_le (m := 1) (by norm_num)
  have c₂ := (contDiff_sepTest hχ_cd hξ₁ hη₂).of_le (m := 1) (by norm_num)
  have c₃ := (contDiff_sepTest hχ_cd hη₁ hξ₂).of_le (m := 1) (by norm_num)
  have e : (fun x => affineFun a l x * sepTest χ η₁ η₂ x) = fun x =>
      (a + l 0 * (L / 2) - 1) * sepTest χ η₁ η₂ x + sepTest χ' η₁ η₂ x +
        (l 1 * sepTest χ ξ₁ η₂ x + l 2 * sepTest χ η₁ ξ₂ x) := by
    funext x
    simp only [affineFun, sepTest, Fin.sum_univ_three, χ', ξ₁, ξ₂]
    ring
  have hcombo : ContDiff ℝ 1 fun x =>
      (a + l 0 * (L / 2) - 1) * sepTest χ η₁ η₂ x + sepTest χ' η₁ η₂ x +
        (l 1 * sepTest χ ξ₁ η₂ x + l 2 * sepTest χ η₁ ξ₂ x) :=
    ((contDiff_const.mul c₀).add c₁).add ((contDiff_const.mul c₂).add (contDiff_const.mul c₃))
  rw [embH1_congr hL e _ hcombo, bilin_one_embH1_four hL w c₀ c₁ c₂ c₃ _ _ _ hcombo]
  have b₀ := abs_pairing_sepTest_le hL hR₀_lo hR₀_hi ha₁ h1 hb₁ ha₂ h2 hb₂ hw hharm hχ_cd hη₁ hη₂
    hχ_zero hχ_one hη₁_0 hη₂_0
  have b₁' := abs_pairing_sepTest_le hL hR₀_lo hR₀_hi ha₁ h1 hb₁ ha₂ h2 hb₂ hw hharm hχ' hη₁ hη₂
    hχ'_zero hχ'_one hη₁_0 hη₂_0
  have b₂' := abs_pairing_sepTest_le hL hR₀_lo hR₀_hi ha₁ h1 hb₁ ha₂ h2 hb₂ hw hharm hχ_cd hξ₁ hη₂
    hχ_zero hχ_one hξ₁_0 hη₂_0
  have b₃ := abs_pairing_sepTest_le hL hR₀_lo hR₀_hi ha₁ h1 hb₁ ha₂ h2 hb₂ hw hharm hχ_cd hη₁ hξ₂
    hχ_zero hχ_one hη₁_0 hξ₂_0
  obtain ⟨hI₁, hI₂⟩ :=
    faceL1_mul_coord_le (L := L) (η₁ := η₁) (η₂ := η₂) hη₁.continuous hη₂.continuous
  set B₀ := h1AnisoBilin L (fun _ => 1) w (embH1 L hL (sepTest χ η₁ η₂) c₀)
  set B₁ := h1AnisoBilin L (fun _ => 1) w (embH1 L hL (sepTest χ' η₁ η₂) c₁)
  set B₂ := h1AnisoBilin L (fun _ => 1) w (embH1 L hL (sepTest χ ξ₁ η₂) c₂)
  set B₃ := h1AnisoBilin L (fun _ => 1) w (embH1 L hL (sepTest χ η₁ ξ₂) c₃)
  change |B₀| ≤ P * I at b₀
  change |B₁| ≤ P * I at b₁'
  change |B₂| ≤ P * faceL1 L ξ₁ η₂ at b₂'
  change |B₃| ≤ P * faceL1 L η₁ ξ₂ at b₃
  have hb₂'' : |B₂| ≤ P * (L / 2 * I) := b₂'.trans (mul_le_mul_of_nonneg_left hI₁ hP)
  have hb₃' : |B₃| ≤ P * (L / 2 * I) := b₃.trans (mul_le_mul_of_nonneg_left hI₂ hP)
  calc |(a + l 0 * (L / 2) - 1) * B₀ + B₁ + (l 1 * B₂ + l 2 * B₃)|
      ≤ |a + l 0 * (L / 2) - 1| * |B₀| + |B₁| + (|l 1| * |B₂| + |l 2| * |B₃|) := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_)
          ((abs_add_le _ _).trans ?_))
        · rw [abs_mul]
        · rw [abs_mul, abs_mul]
    _ ≤ |a + l 0 * (L / 2) - 1| * (P * I) + P * I +
          (|l 1| * (P * (L / 2 * I)) + |l 2| * (P * (L / 2 * I))) := by
        gcongr
    _ = _ := by ring

end Front

/-! ## In the layer, `s g = (a + l · x) g` -/

section LayerMul

variable {L R m A : ℝ} {γ s : R3 → ℝ} {a : ℝ} {l : Fin 3 → ℝ}

/-- For an input vanishing on the core, multiplying by `s` is multiplying by `a + l · x`. -/
theorem h1MulSmooth_embH1_layer (hL : 0 < L) (hs : AffineLayer L R m A γ s a l) {ψ : R3 → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (h0 : ∀ x, supNorm3 x < R → ψ x = 0) :
    h1MulSmooth L hs.contDiff (embH1 L hL ψ hψ) =
      embH1 L hL (fun x => affineFun a l x * ψ x)
        (((contDiff_affineFun a l).of_le (by simp)).mul hψ) := by
  have hs1 : ContDiff ℝ 1 s := hs.contDiff.of_le (by norm_num)
  have hσ1 : ContDiff ℝ 1 (affineFun a l) := (contDiff_affineFun a l).of_le (by simp)
  rw [h1MulSmooth_embH1 hL hs.contDiff hψ]
  refine h1_ext ?_
  filter_upwards [h1c_embH1_ae hL (hs1.mul hψ), h1c_embH1_ae hL (hσ1.mul hψ), ae_supNorm3_lt L]
    with x h1 h2 hxL
  rcases lt_or_ge (supNorm3 x) R with hx | hx
  · have hz := eventuallyEq_zero_of_core h0 hx
    have e1 : (fun y => s y * ψ y) =ᶠ[𝓝 x] fun _ => 0 := hz.mono fun y hy => by
      simp only at hy ⊢; rw [hy, mul_zero]
    have e2 : (fun y => affineFun a l y * ψ y) =ᶠ[𝓝 x] fun _ => 0 := hz.mono fun y hy => by
      simp only at hy ⊢; rw [hy, mul_zero]
    refine ⟨by rw [h1.1, h2.1, h0 x hx, mul_zero, mul_zero], fun j => ?_⟩
    rw [h1.2 j, h2.2 j, gradVec_eq_zero_of_eventuallyEq e1, gradVec_eq_zero_of_eventuallyEq e2]
  · have hsx : s x = affineFun a l x := hs.eq x hx hxL.le
    refine ⟨by rw [h1.1, h2.1, hsx], fun j => ?_⟩
    rw [h1.2 j, h2.2 j,
      gradVec_mul (hs1.differentiable (by norm_num)) (hψ.differentiable (by norm_num)),
      gradVec_mul (hσ1.differentiable (by norm_num)) (hψ.differentiable (by norm_num)), hsx,
      hs.grad x hx hxL j, gradVec_affineFun]

end LayerMul

/-! ## The other faces, by the symmetries of the cube -/

section Faces

theorem supNorm3_faceIso_symm (j : Fin 3) (x : R3) :
    supNorm3 ((faceIso j true).symm x) = supNorm3 x := by
  unfold supNorm3
  have h2 : max |x 2| (max |x 1| |x 0|) = max |x 0| (max |x 1| |x 2|) := by
    rw [max_comm |x 1| |x 0|, max_left_comm, max_comm |x 2| |x 1|]
  fin_cases j
  · simp [faceIso_symm_apply, Equiv.swap_apply_def]
  · simpa [faceIso_symm_apply, Equiv.swap_apply_def] using max_left_comm |x 1| |x 0| |x 2|
  · simpa [faceIso_symm_apply, Equiv.swap_apply_def] using h2

theorem affineFun_faceIso_symm (a : ℝ) (l : Fin 3 → ℝ) (j : Fin 3) (x : R3) :
    affineFun a (fun k => l (Equiv.swap 0 j k)) ((faceIso j true).symm x) = affineFun a l x := by
  unfold affineFun
  congr 1
  simp only [faceIso_symm_apply, Bool.not_true, Bool.false_eq_true, and_false, ite_false, one_mul]
  exact Equiv.sum_comp (Equiv.swap 0 j) (fun k => l k * x k)

theorem h1ValNormSq_pullbackH1Face {L : ℝ} (hL : 0 < L) (j : Fin 3) (σ : Bool) (u : H1Box3 L) :
    h1ValNormSq L (pullbackH1Face hL j σ u) = h1ValNormSq L u := by
  rw [h1ValNormSq_eq_h1c, h1ValNormSq_eq_h1c]
  have hmp := measurePreserving_faceIso (L := L) j σ
  rw [← hmp.integral_comp (faceIso j σ).toHomeomorph.measurableEmbedding
    (fun y => h1c u 0 y ^ 2)]
  refine integral_congr_ae ?_
  filter_upwards [pullbackH1Face_ae hL j σ u] with x hx
  change ((pullbackH1Face hL j σ u).1 x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 = _
  rw [hx.1]

theorem norm_h1ValLp_pullbackH1Face {L : ℝ} (hL : 0 < L) (j : Fin 3) (σ : Bool) (u : H1Box3 L) :
    ‖h1ValLp L (pullbackH1Face hL j σ u)‖ = ‖h1ValLp L u‖ := by
  have h := h1ValNormSq_pullbackH1Face hL j σ u
  unfold h1ValNormSq at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- A point of the face `x_j = L/2`. -/
theorem supNorm3_single (j : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    supNorm3 (EuclideanSpace.single j t : R3) = t := by
  unfold supNorm3
  fin_cases j <;> simp [abs_of_nonneg ht, ht]

/-- The value of the layer root on the face point `L/2 · e_j` bounds `a + l_j L/2`. -/
theorem abs_affine_face_le {L R m A : ℝ} {γ s : R3 → ℝ} {a : ℝ} {l : Fin 3 → ℝ}
    (hL : 0 < L) (hm : 0 < m) (hs : AffineLayer L R m A γ s a l) (hR : R ≤ L / 2) (j : Fin 3) :
    |a + l j * (L / 2)| ≤ A := by
  have hp := supNorm3_single (t := L / 2) j (by linarith)
  have heq := hs.eq (EuclideanSpace.single j (L / 2)) (by rw [hp]; exact hR) hp.le
  have hsum : ∑ k, l k * (EuclideanSpace.single j (L / 2) : R3) k = l j * (L / 2) := by
    simp
  rw [hsum] at heq
  rw [← heq, abs_of_pos (hm.trans_le (hs.bnd _).1)]
  exact (hs.bnd _).2

/-- The constant of the face bound. -/
def faceK (L R₀ A c : ℝ) : ℝ :=
  faceNormalConst L R₀ * slabCoeffConst L R₀ * (A + 2 + A * L) * A * √(L ^ 2 / 12) / c

variable {L R m A c C : ℝ} (hL : 0 < L) (hc : 0 < c) (hm : 0 < m) {γ s : R3 → ℝ} {a : ℝ}
  {l : Fin 3 → ℝ} (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C)
  (hs : AffineLayer L R m A γ s a l)

include hm hs in
/-- **The core energy bound on the face `x_j = L/2` (piece P4b).** For the separable input
`g = (χ(x₀) η₁(x₁) η₂(x₂)) ∘ faceIso⁻¹` on the face `x_j = L/2`,
`√E_core(u_g) ≤ faceK · ∫_F |η₁ η₂|`. -/
theorem sqrt_coreEnergy_le_face {R₀ a₁ b₁ a₂ b₂ : ℝ} (hRR₀ : R ≤ R₀)
    (hR₀_lo : -L / 2 ≤ R₀) (hR₀_hi : R₀ < L / 2)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2) (j : Fin 3)
    {χ η₁ η₂ : ℝ → ℝ} (hχ_cd : ContDiff ℝ 2 χ) (hη₁ : ContDiff ℝ 2 η₁) (hη₂ : ContDiff ℝ 2 η₂)
    (hχ_zero : ∀ t, t ≤ (R₀ + L / 2) / 2 → χ t = 0) (hχ_one : χ (L / 2) = 1)
    (hη₁_0 : ∀ t, t ≤ a₁ ∨ b₁ ≤ t → η₁ t = 0) (hη₂_0 : ∀ t, t ≤ a₂ ∨ b₂ ≤ t → η₂ t = 0) :
    √(coreEnergy R (weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ)
        (isAnisoElliptic_isoMat3 hb) (embH1 L hL (sepTest χ η₁ η₂ ∘ (faceIso j true).symm)
          (contDiff_comp_faceIso_symm j true
            ((contDiff_sepTest hχ_cd hη₁ hη₂).of_le (by norm_num)))))) ≤
      faceK L R₀ A c * faceL1 L η₁ η₂ := by
  set T := faceIso j true
  have hAm : 0 < A := hm.trans_le ((hs.bnd 0).1.trans (hs.bnd 0).2)
  have hψ2 := contDiff_sepTest hχ_cd hη₁ hη₂
  have hψ1 : ContDiff ℝ 1 (sepTest χ η₁ η₂) := hψ2.of_le (by norm_num)
  -- the input vanishes on the core
  have hth : R < (R₀ + L / 2) / 2 := by linarith
  have h0 : ∀ x, supNorm3 x < R → (sepTest χ η₁ η₂ ∘ T.symm) x = 0 := fun x hx => by
    have : (T.symm x) 0 ≤ (R₀ + L / 2) / 2 := by
      have := (le_abs_self _).trans (abs_le_supNorm3 (T.symm x) 0)
      rw [supNorm3_faceIso_symm] at this
      linarith
    simp [sepTest, hχ_zero _ this]
  have hG := layerSupported_embH1 hL (contDiff_comp_faceIso_symm j true hψ1) h0
  set I := faceL1 L η₁ η₂
  have hI : 0 ≤ I := faceL1_nonneg L η₁ η₂
  set K := faceNormalConst L R₀ * slabCoeffConst L R₀ * (A + 2 + A * L) * I
  have hK : 0 ≤ K := by
    have := faceNormalConst_nonneg hL hR₀_hi
    have := slabCoeffConst_nonneg hL hR₀_hi
    positivity
  have key := sqrt_coreEnergy_le_of_pairing_bound hL hc hm hγ hb hs hG hK ?_
  · refine key.trans_eq ?_
    unfold faceK
    ring
  intro ζ hζ hharm
  set l' : Fin 3 → ℝ := fun k => l (Equiv.swap 0 j k)
  set φ : R3 → ℝ := fun x => affineFun a l' x * sepTest χ η₁ η₂ x
  have hφ1 : ContDiff ℝ 1 φ := ((contDiff_affineFun a l').of_le (by simp)).mul hψ1
  have hφT : φ ∘ T.symm = fun x => affineFun a l x * (sepTest χ η₁ η₂ ∘ T.symm) x := by
    funext x
    simp only [φ, Function.comp_apply, l']
    rw [affineFun_faceIso_symm]
  have hprops := pullbackH1Face_props hL j true hζ
  rw [h1MulSmooth_embH1_layer hL hs _ h0,
    embH1_congr hL hφT.symm _
      (hφ1.comp T.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff),
    ← hprops.2.2 φ hφ1]
  -- harmonicity of the pullback near the front face
  have hharm' : ∀ (ϕ : R3 → ℝ) (hϕ : ContDiff ℝ 2 ϕ), VanishesBoxBdryR L ϕ →
      (∀ x : R3, x 0 ≤ R₀ → ϕ x = 0) →
      h1AnisoBilin L (fun _ => 1) (pullbackH1Face hL j true ζ)
        (embH1 L hL ϕ (hϕ.of_le (by norm_num))) = 0 := by
    intro ϕ hϕ hϕb hϕ0
    rw [hprops.2.2 ϕ (hϕ.of_le (by norm_num))]
    refine hharm (ϕ ∘ T.symm) (contDiff_comp_faceIso_symm j true hϕ)
      (vanishesBoxBdryR_comp_faceIso_symm hL j true hϕ.continuous hϕb) fun x hx => ?_
    refine hϕ0 _ ?_
    have := (le_abs_self _).trans (abs_le_supNorm3 (T.symm x) 0)
    rw [supNorm3_faceIso_symm] at this
    linarith
  have hbd := abs_pairing_affine_sep_le hL hR₀_lo hR₀_hi ha₁ h1 hb₁ ha₂ h2 hb₂ hprops.1 hharm'
    hχ_cd hη₁ hη₂ hχ_zero hχ_one hη₁_0 hη₂_0 a l'
  rw [norm_h1ValLp_pullbackH1Face] at hbd
  refine hbd.trans ?_
  -- the coefficient bound
  have hM : |a + l' 0 * (L / 2) - 1| + 1 + (|l' 1| + |l' 2|) * (L / 2) ≤ A + 2 + A * L := by
    have h0' : l' 0 = l j := by simp [l']
    have hf := abs_affine_face_le hL hm hs (hRR₀.trans hR₀_hi.le) j
    rw [h0']
    have e1 : |a + l j * (L / 2) - 1| ≤ A + 1 := by
      have := abs_sub (a + l j * (L / 2)) 1
      rw [abs_one] at this
      linarith
    have e2 : (|l' 1| + |l' 2|) * (L / 2) ≤ (A + A) * (L / 2) :=
      mul_le_mul_of_nonneg_right (add_le_add (hs.slope _) (hs.slope _)) (by linarith)
    linarith
  have hP : 0 ≤ faceNormalConst L R₀ * (slabCoeffConst L R₀ * ‖h1ValLp L ζ‖) :=
    mul_nonneg (faceNormalConst_nonneg hL hR₀_hi)
      (mul_nonneg (slabCoeffConst_nonneg hL hR₀_hi) (norm_nonneg _))
  calc _ ≤ faceNormalConst L R₀ * (slabCoeffConst L R₀ * ‖h1ValLp L ζ‖) * (A + 2 + A * L) * I :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hP) hI
    _ = K * ‖h1ValLp L ζ‖ := by ring

include hm hs in
/-- The squared form: `E_core(u_g) ≤ (faceK · ‖g‖_{L¹(F)})²`. -/
theorem coreEnergy_le_face {R₀ a₁ b₁ a₂ b₂ : ℝ} (hRR₀ : R ≤ R₀)
    (hR₀_lo : -L / 2 ≤ R₀) (hR₀_hi : R₀ < L / 2)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2) (j : Fin 3)
    {χ η₁ η₂ : ℝ → ℝ} (hχ_cd : ContDiff ℝ 2 χ) (hη₁ : ContDiff ℝ 2 η₁) (hη₂ : ContDiff ℝ 2 η₂)
    (hχ_zero : ∀ t, t ≤ (R₀ + L / 2) / 2 → χ t = 0) (hχ_one : χ (L / 2) = 1)
    (hη₁_0 : ∀ t, t ≤ a₁ ∨ b₁ ≤ t → η₁ t = 0) (hη₂_0 : ∀ t, t ≤ a₂ ∨ b₂ ≤ t → η₂ t = 0) :
    coreEnergy R (weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ)
        (isAnisoElliptic_isoMat3 hb) (embH1 L hL (sepTest χ η₁ η₂ ∘ (faceIso j true).symm)
          (contDiff_comp_faceIso_symm j true
            ((contDiff_sepTest hχ_cd hη₁ hη₂).of_le (by norm_num))))) ≤
      (faceK L R₀ A c * faceL1 L η₁ η₂) ^ 2 := by
  have h := sqrt_coreEnergy_le_face hL hc hm hγ hb hs hRR₀ hR₀_lo hR₀_hi ha₁ h1 hb₁ ha₂ h2 hb₂ j
    hχ_cd hη₁ hη₂ hχ_zero hχ_one hη₁_0 hη₂_0
  calc _ = √(coreEnergy R (weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ)
        (isAnisoElliptic_isoMat3 hb) (embH1 L hL (sepTest χ η₁ η₂ ∘ (faceIso j true).symm)
          (contDiff_comp_faceIso_symm j true
            ((contDiff_sepTest hχ_cd hη₁ hη₂).of_le (by norm_num)))))) ^ 2 :=
        (Real.sq_sqrt (coreEnergy_nonneg _ _)).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

end Faces

/-! ## The interior remainder is `O(‖g‖_{L¹} ‖h‖_{L¹})` -/

section Remainder

variable {L R m A c C : ℝ} (hL : 0 < L) (hc : 0 < c) (hm : 0 < m) {γ γ₀ s s₀ : R3 → ℝ} {a : ℝ}
  {l : Fin 3 → ℝ} (hγ : Continuous γ) (hγ₀ : Continuous γ₀) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C)
  (hb₀ : ∀ x, c ≤ γ₀ x ∧ γ₀ x ≤ C) (hs : AffineLayer L R m A γ s a l)
  (hs₀ : AffineLayer L R m A γ₀ s₀ a l)

include hm hs hs₀ in
/-- **The remainder of piece P4.** Two conductivities with the same affine layer
(`√γ = √γ₀ = a + l · x` in `{R ≤ ‖x‖_∞}`), a separable input `g` on the face `x_{j_D} = L/2` and a
separable output `h` on the face `x_{j_N} = L/2`:
`|D_γ(g, h) - D_{γ₀}(g, h)| ≤ (C - c) (faceK ‖h‖_{L¹}) (faceK ‖g‖_{L¹})`. -/
theorem abs_remainder_le_L1_faces {R₀ : ℝ} (hRR₀ : R ≤ R₀)
    (hR₀_lo : -L / 2 ≤ R₀) (hR₀_hi : R₀ < L / 2) (jD jN : Fin 3)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {χ η₁ η₂ : ℝ → ℝ} (hχ_cd : ContDiff ℝ 2 χ) (hη₁ : ContDiff ℝ 2 η₁) (hη₂ : ContDiff ℝ 2 η₂)
    (hχ_zero : ∀ t, t ≤ (R₀ + L / 2) / 2 → χ t = 0) (hχ_one : χ (L / 2) = 1)
    (hη₁_0 : ∀ t, t ≤ a₁ ∨ b₁ ≤ t → η₁ t = 0) (hη₂_0 : ∀ t, t ≤ a₂ ∨ b₂ ≤ t → η₂ t = 0)
    {a₁' b₁' a₂' b₂' : ℝ} (ha₁' : -L / 2 ≤ a₁') (h1' : a₁' < b₁') (hb₁' : b₁' ≤ L / 2)
    (ha₂' : -L / 2 ≤ a₂') (h2' : a₂' < b₂') (hb₂' : b₂' ≤ L / 2)
    {χ' θ₁ θ₂ : ℝ → ℝ} (hχ'_cd : ContDiff ℝ 2 χ') (hθ₁ : ContDiff ℝ 2 θ₁)
    (hθ₂ : ContDiff ℝ 2 θ₂)
    (hχ'_zero : ∀ t, t ≤ (R₀ + L / 2) / 2 → χ' t = 0) (hχ'_one : χ' (L / 2) = 1)
    (hθ₁_0 : ∀ t, t ≤ a₁' ∨ b₁' ≤ t → θ₁ t = 0) (hθ₂_0 : ∀ t, t ≤ a₂' ∨ b₂' ≤ t → θ₂ t = 0) :
    |weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
        (embH1 L hL (sepTest χ η₁ η₂ ∘ (faceIso jD true).symm)
          (contDiff_comp_faceIso_symm jD true
            ((contDiff_sepTest hχ_cd hη₁ hη₂).of_le (by norm_num))))
        (embH1 L hL (sepTest χ' θ₁ θ₂ ∘ (faceIso jN true).symm)
          (contDiff_comp_faceIso_symm jN true
            ((contDiff_sepTest hχ'_cd hθ₁ hθ₂).of_le (by norm_num)))) -
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₀) (isAnisoElliptic_isoMat3 hb₀)
        (embH1 L hL (sepTest χ η₁ η₂ ∘ (faceIso jD true).symm)
          (contDiff_comp_faceIso_symm jD true
            ((contDiff_sepTest hχ_cd hη₁ hη₂).of_le (by norm_num))))
        (embH1 L hL (sepTest χ' θ₁ θ₂ ∘ (faceIso jN true).symm)
          (contDiff_comp_faceIso_symm jN true
            ((contDiff_sepTest hχ'_cd hθ₁ hθ₂).of_le (by norm_num))))| ≤
      (C - c) * ((faceK L R₀ A c * faceL1 L θ₁ θ₂) * (faceK L R₀ A c * faceL1 L η₁ η₂)) := by
  have hagree : ∀ x, R ≤ supNorm3 x → supNorm3 x < L / 2 → γ x = γ₀ x := fun x hR hx => by
    rw [hs.sq, hs₀.sq, hs.eq x hR hx.le, hs₀.eq x hR hx.le]
  have hCc : 0 ≤ C - c := by linarith [(hb 0).1, (hb 0).2]
  refine (abs_remainder_le_core_energy hL hc hγ hγ₀ hb hb₀ hagree _ _).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) ?_) hCc
  · exact sqrt_coreEnergy_le_face hL hc hm hγ₀ hb₀ hs₀ hRR₀ hR₀_lo hR₀_hi ha₁' h1' hb₁' ha₂' h2'
      hb₂' jN hχ'_cd hθ₁ hθ₂ hχ'_zero hχ'_one hθ₁_0 hθ₂_0
  · exact sqrt_coreEnergy_le_face hL hc hm hγ hb hs hRR₀ hR₀_lo hR₀_hi ha₁ h1 hb₁ ha₂ h2 hb₂ jD
      hχ_cd hη₁ hη₂ hχ_zero hχ_one hη₁_0 hη₂_0
  · exact (Real.sqrt_nonneg _).trans (sqrt_coreEnergy_le_face hL hc hm hγ₀ hb₀ hs₀ hRR₀ hR₀_lo
      hR₀_hi ha₁' h1' hb₁' ha₂' h2' hb₂' jN hχ'_cd hθ₁ hθ₂ hχ'_zero hχ'_one hθ₁_0 hθ₂_0)

end Remainder

end MathlibExt.Analysis.Scattering.CoreEnergyDuality3D
