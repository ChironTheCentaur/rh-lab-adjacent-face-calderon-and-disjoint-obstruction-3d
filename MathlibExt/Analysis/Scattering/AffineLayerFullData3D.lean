/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D
public import MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D

/-!
# All boundary data from two tiny patches, across an unknown affine layer (AH106a, seventh rung)

In the earlier rungs the conductivity is constant near the boundary. Here its square root is an
affine function there, `√γ = a + l · x`, with unknown coefficients. This is the simplest layer that
is not constant and in which the Liouville potential `Δ√γ/√γ` still vanishes.

## Results

* `full_data_of_overlapping_patches`: let `γ₁`, `γ₂` belong to `AffineLayerClass`: `C²`, values in
  `[c, C]`, a `β`-Hölder gradient on the closed box, and `√γ` affine in the box off `B̄(0, R)`,
  `2R < L`. If the data for inputs on `V_D` and outputs on `V_N` agree up to `ε ≤ 1`, where the two
  open sets share a boundary point, then for **all** boundary data
  `|⟨(Λ_{γ₁} - Λ_{γ₂}) g, h⟩| ≤ K ε^τ ‖g‖ ‖h‖`. `K` and `τ > 0` depend only on the patches and on
  the class.
* `full_data_eq_of_overlapping_patches`: exact data on the patches determine the whole map.
* `full_data_of_patches`: the same for any two patches, disjoint or on different faces, when the two
  layers are already known to be `η`-close.
* `affineLayerClass_witness`: the class contains `√γ = 4L + x₀`.

## Route

1. *Change of unknown* (`bilin_mul_layer`). With `s = √γ` and `u` a solution, `s u` is harmonic in
   the layer against test functions that vanish there on the boundary; for other test functions a
   boundary term `l · ∫ ∇(g f)` appears, which depends on `u` only through its boundary values `g`.
2. *Comparison* (`flux_compare`). For `v = s₁ u₁ - s₂ u₂` the flux through the boundary is the
   difference of the data, up to the difference of the layers.
3. *One pass* (`exists_pass`). `v - (s₁ - s₂) g` has zero trace and small flux on the patch, so it
   is small in a ball inside the box (`crossing`, fifth rung), hence `v` is small on a frame
   (`frame_small_of_layer`). An energy estimate up to the boundary (`collar_energy`) turns this into
   small energy in the whole collar, and `abs_dtnGap_le_of_frame` reads off the data for every `h`.
4. *Two passes* (`full_data_of_patches`). By the symmetry of `Λ` the second pass exchanges input
   and output.
5. *The unknown layer* (`layersClose_of_overlap`): where the patches overlap, the sixth rung gives
   value and gradient of `γ`, which are the coefficients of the affine function.

## What is not claimed

* Nothing is said about `γ₁ - γ₂` in the interior. The full-data theorem of this library asks for
  `γ = 1` near the boundary, which fails here.
* For the unknown layer the patches must share a boundary point.
* `K` and `τ` are not computed; `τ` is extremely small.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AffineLayerFullData3D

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

/-! ## `H¹` functions on the box, coordinate by coordinate -/

theorem h1_ext {L : ℝ} {D F : H1Box3 L}
    (h : ∀ᵐ x ∂(μBox3 L), h1c D 0 x = h1c F 0 x ∧ ∀ j : Fin 3, h1c D j.succ x = h1c F j.succ x) :
    D = F := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h] with x hx
  ext k
  exact Fin.cases hx.1 hx.2 k

theorem norm_sq_eq_integral {L : ℝ} (u : H1Box3 L) :
    ‖u‖ ^ 2 = ∫ x, (h1c u 0 x ^ 2 + ∑ j : Fin 3, h1c u j.succ x ^ 2) ∂(μBox3 L) := by
  rw [h1_norm_sq_eq, h1ValNormSq_eq_h1c, h1GradNormSq_eq_h1c, integral_add]
  · exact integrable_sq_of_memLp (memLp_h1c L u 0)
  · exact integrable_finsetSum _ fun j _ => integrable_sq_of_memLp (memLp_h1c L u j.succ)

theorem integrable_norm_sq {L : ℝ} (u : H1Box3 L) :
    Integrable (fun x => h1c u 0 x ^ 2 + ∑ j : Fin 3, h1c u j.succ x ^ 2) (μBox3 L) :=
  (integrable_sq_of_memLp (memLp_h1c L u 0)).add
    (integrable_finsetSum _ fun j _ => integrable_sq_of_memLp (memLp_h1c L u j.succ))

theorem boxNorm_eq_norm {L : ℝ} (u : H1Box3 L) : boxNorm L u = ‖u‖ := by
  rw [boxNorm, ← h1_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]

theorem sqrt_grad_le_norm {L : ℝ} (u : H1Box3 L) : √(h1GradNormSq L u) ≤ ‖u‖ := by
  rw [← boxNorm_eq_norm]
  refine Real.sqrt_le_sqrt ?_
  rw [h1ValNormSq_eq_h1c]
  linarith [integral_nonneg (μ := μBox3 L) fun x => sq_nonneg (h1c u 0 x)]

theorem sqrt_val_le_norm {L : ℝ} (u : H1Box3 L) : √(h1ValNormSq L u) ≤ ‖u‖ := by
  rw [← boxNorm_eq_norm]
  refine Real.sqrt_le_sqrt ?_
  rw [h1GradNormSq_eq_h1c]
  have h : 0 ≤ ∫ x, ∑ j : Fin 3, h1c u j.succ x ^ 2 ∂(μBox3 L) :=
    integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

/-- A pointwise bound of the coordinates of `D` by those of `F` bounds the norms. -/
theorem norm_le_of_coeff {L b : ℝ} (hb : 0 ≤ b) {D F : H1Box3 L}
    (h : ∀ᵐ x ∂(μBox3 L), |h1c D 0 x| ≤ b * |h1c F 0 x| ∧
      ∀ j : Fin 3, |h1c D j.succ x| ≤ b * (|h1c F j.succ x| + |h1c F 0 x|)) :
    ‖D‖ ≤ 3 * b * ‖F‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, norm_sq_eq_integral, norm_sq_eq_integral, ← integral_const_mul]
  refine integral_mono_ae (integrable_norm_sq D) ((integrable_norm_sq F).const_mul _) ?_
  filter_upwards [h] with x ⟨h0, hj⟩
  have k0 : h1c D 0 x ^ 2 ≤ b ^ 2 * h1c F 0 x ^ 2 := by
    rw [← sq_abs, ← sq_abs (h1c F 0 x), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have kj : ∀ j : Fin 3, h1c D j.succ x ^ 2 ≤
      b ^ 2 * (2 * h1c F j.succ x ^ 2 + 2 * h1c F 0 x ^ 2) := fun j => by
    rw [← sq_abs, ← sq_abs (h1c F 0 x), ← sq_abs (h1c F j.succ x)]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hj j) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (|h1c F j.succ x| - |h1c F 0 x|)]) (sq_nonneg b)
  simp only [Fin.sum_univ_three]
  have hb2 := sq_nonneg b
  nlinarith [kj 0, kj 1, kj 2, mul_nonneg hb2 (sq_nonneg (h1c F 0 x)),
    mul_nonneg hb2 (sq_nonneg (h1c F (0 : Fin 3).succ x)),
    mul_nonneg hb2 (sq_nonneg (h1c F (1 : Fin 3).succ x)),
    mul_nonneg hb2 (sq_nonneg (h1c F (2 : Fin 3).succ x))]

theorem continuous_integral_mul_h1c {L : ℝ} {a : R3 → ℝ} (ha : MemLp a 2 (μBox3 L)) (k : Fin 4) :
    Continuous fun w : H1Box3 L => ∫ x, a x * h1c w k x ∂(μBox3 L) := by
  have key : ∀ w : H1Box3 L, ∫ x, a x * h1c w k x ∂(μBox3 L) =
      inner ℝ (ha.toLp a) ((EuclideanSpace.proj (𝕜 := ℝ) k).compLpL 2 (μBox3 L) w.1) := fun w => by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, (EuclideanSpace.proj (𝕜 := ℝ) k).coeFn_compLp w.1] with x h1 h2
    have h3 : ((EuclideanSpace.proj (𝕜 := ℝ) k).compLpL 2 (μBox3 L) w.1) x = h1c w k x := h2
    rw [h1, h3]
    simp [mul_comm]
  simp only [key]
  exact continuous_const.inner
    (((EuclideanSpace.proj (𝕜 := ℝ) k).compLpL 2 (μBox3 L)).continuous.comp continuous_subtype_val)

/-- The boundary form `∫_Q ∂ⱼ(f w)`, defined for two `H¹` functions. -/
def bdryForm {L : ℝ} (j : Fin 3) (f w : H1Box3 L) : ℝ :=
  ∫ x, (h1c f 0 x * h1c w j.succ x + h1c f j.succ x * h1c w 0 x) ∂(μBox3 L)

theorem bdryForm_comm {L : ℝ} (j : Fin 3) (f w : H1Box3 L) : bdryForm j f w = bdryForm j w f :=
  integral_congr_ae (ae_of_all _ fun x => by ring)

/-- `∫_Q ∂ⱼ(f w) = 0` as soon as one factor has zero trace. -/
theorem bdryForm_eq_zero {L : ℝ} (hL : 0 < L) (j : Fin 3) (f : H1Box3 L) {w : H1Box3 L}
    (hw : w ∈ H10Box3 L hL) : bdryForm j f w = 0 := by
  have hs : ∀ u : H1Box3 L, bdryForm j f u = (∫ x, h1c f 0 x * h1c u j.succ x ∂(μBox3 L)) +
      ∫ x, h1c f j.succ x * h1c u 0 x ∂(μBox3 L) := fun u =>
    integral_add (integrable_h1c_mul L f u 0 j.succ) (integrable_h1c_mul L f u j.succ 0)
  refine H10Box3_closed_prop hL (P := fun u => bdryForm j f u = 0) ?_ (fun e he hb => ?_) w hw
  · simp only [hs]
    exact isClosed_eq ((continuous_integral_mul_h1c (memLp_h1c L f 0) j.succ).add
      (continuous_integral_mul_h1c (memLp_h1c L f j.succ) 0)) continuous_const
  · rw [← integral_weakGrad_eq_zero f he hb j]
    refine integral_congr_ae ?_
    filter_upwards [h1c_embH1_ae hL (he.of_le (by norm_num))] with x h2
    rw [h2.1, h2.2]

theorem bdryForm_sub_left {L : ℝ} (j : Fin 3) (f g w : H1Box3 L) :
    bdryForm j (f - g) w = bdryForm j f w - bdryForm j g w := by
  have hI : ∀ u : H1Box3 L, Integrable (fun x => h1c u 0 x * h1c w j.succ x +
      h1c u j.succ x * h1c w 0 x) (μBox3 L) := fun u =>
    (integrable_h1c_mul L u w 0 j.succ).add (integrable_h1c_mul L u w j.succ 0)
  unfold bdryForm
  rw [← integral_sub (hI f) (hI g)]
  refine integral_congr_ae ?_
  filter_upwards [h1c_sub_ae L f g] with x hx
  rw [hx, hx]; ring

theorem integral_abs_h1c_mul_le {L : ℝ} (u w : H1Box3 L) (i k : Fin 4) :
    ∫ x, |h1c u i x| * |h1c w k x| ∂(μBox3 L) ≤ ‖u‖ * ‖w‖ := by
  have hn : ∀ (u : H1Box3 L) (i : Fin 4), √(∫ x, h1c u i x ^ 2 ∂(μBox3 L)) ≤ ‖u‖ := fun u i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [← h1ValNormSq_eq_h1c]; exact sqrt_val_le_norm u
    · exact (Real.sqrt_le_sqrt (integral_h1c_succ_sq_le L u j)).trans (sqrt_grad_le_norm u)
  exact (integral_abs_mul_le_sqrt _ (memLp_h1c L u i) (memLp_h1c L w k)).trans
    (mul_le_mul (hn u i) (hn w k) (Real.sqrt_nonneg _) (norm_nonneg _))

theorem abs_integral_mul_le {L : ℝ} (u w : H1Box3 L) (i k : Fin 4) :
    |∫ x, h1c u i x * h1c w k x ∂(μBox3 L)| ≤ ‖u‖ * ‖w‖ := by
  refine abs_integral_le_integral_abs.trans ?_
  simp only [abs_mul]
  exact integral_abs_h1c_mul_le u w i k

theorem abs_bdryForm_le {L : ℝ} (j : Fin 3) (f w : H1Box3 L) :
    |bdryForm j f w| ≤ 2 * (‖f‖ * ‖w‖) := by
  unfold bdryForm
  rw [integral_add (integrable_h1c_mul L f w 0 j.succ) (integrable_h1c_mul L f w j.succ 0)]
  linarith [abs_add_le (∫ x, h1c f 0 x * h1c w j.succ x ∂(μBox3 L))
    (∫ x, h1c f j.succ x * h1c w 0 x ∂(μBox3 L)), abs_integral_mul_le f w 0 j.succ,
    abs_integral_mul_le f w j.succ 0]

/-! ## An affine layer -/

/-- `f` vanishes, with its gradient, in the core `{‖x‖_∞ < σ}`. -/
def LayerSupported {L : ℝ} (σ : ℝ) (f : H1Box3 L) : Prop :=
  ∀ᵐ x ∂(μBox3 L), supNorm3 x < σ → ∀ k : Fin 4, h1c f k x = 0

/-- **An affine layer.** `γ = s²` with `s` of class `C²` and `m ≤ s ≤ A`, and in the layer
`{σ ≤ ‖x‖_∞ ≤ L/2}` of the box `s` is the affine function `a + l · x`. In that layer the Liouville
potential `Δ√γ/√γ` vanishes. -/
structure AffineLayer (L σ m A : ℝ) (γ s : R3 → ℝ) (a : ℝ) (l : Fin 3 → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 s
  sq : ∀ x, γ x = s x ^ 2
  bnd : ∀ x, m ≤ s x ∧ s x ≤ A
  eq : ∀ x, σ ≤ supNorm3 x → supNorm3 x ≤ L / 2 → s x = a + ∑ j, l j * x j
  grad : ∀ x, σ ≤ supNorm3 x → supNorm3 x < L / 2 → ∀ j, gradVec s x j = l j
  slope : ∀ j, |l j| ≤ A

theorem gradVec_inv {s : R3 → ℝ} (hs : ContDiff ℝ 2 s) (h0 : ∀ x, s x ≠ 0) (x : R3) (j : Fin 3) :
    gradVec (fun x => (s x)⁻¹) x j = -gradVec s x j / s x ^ 2 := by
  have h := (hs.differentiable (by norm_num) x).hasFDerivAt
  change fderiv ℝ (fun x => (s x)⁻¹) x (EuclideanSpace.single j 1) =
    -fderiv ℝ s x (EuclideanSpace.single j 1) / s x ^ 2
  have h1 : HasFDerivAt (fun x => (s x)⁻¹) (-(s x ^ 2)⁻¹ • fderiv ℝ s x) x :=
    (hasDerivAt_inv (h0 x)).comp_hasFDerivAt x h
  rw [h1.fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem bilin_iso_eq {L : ℝ} (γ : R3 → ℝ) (u v : H1Box3 L) :
    h1AnisoBilin L (isoMat3 γ) u v =
      ∫ x, γ x * ∑ j : Fin 3, h1c u j.succ x * h1c v j.succ x ∂(μBox3 L) := by
  unfold h1AnisoBilin
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [isoMat3, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

section Layer

variable {L σ m A c C : ℝ} {γ s : R3 → ℝ} {a : ℝ} {l : Fin 3 → ℝ}

theorem AffineLayer.ne_zero (hm : 0 < m) (h : AffineLayer L σ m A γ s a l) (x : R3) : s x ≠ 0 :=
  (hm.trans_le (h.bnd x).1).ne'

theorem AffineLayer.inv_contDiff (hm : 0 < m) (h : AffineLayer L σ m A γ s a l) :
    ContDiff ℝ 2 fun x => (s x)⁻¹ :=
  h.contDiff.inv (h.ne_zero hm)

/-- **Change of unknown.** Multiplying by `s = √γ` turns the `γ`-energy into the plain energy,
up to a boundary term, for test functions supported in an affine layer. -/
theorem bilin_mul_layer (hm : 0 < m) (h : AffineLayer L σ m A γ s a l)
    (u : H1Box3 L) {f : H1Box3 L} (hf : LayerSupported σ f) :
    h1AnisoBilin L (fun _ => 1) (h1MulSmooth L h.contDiff u) f =
      h1AnisoBilin L (isoMat3 γ) u (h1MulSmooth L (h.inv_contDiff hm) f) +
        ∑ j, l j * bdryForm j u f := by
  have hI : Integrable (fun x => ∑ j : Fin 3, l j *
      (h1c u 0 x * h1c f j.succ x + h1c u j.succ x * h1c f 0 x)) (μBox3 L) :=
    integrable_finsetSum _ fun j _ => ((integrable_h1c_mul L u f 0 j.succ).add
      (integrable_h1c_mul L u f j.succ 0)).const_mul _
  have e : ∑ j, l j * bdryForm j u f = ∫ x, ∑ j : Fin 3, l j *
      (h1c u 0 x * h1c f j.succ x + h1c u j.succ x * h1c f 0 x) ∂(μBox3 L) := by
    rw [integral_finsetSum _ fun j _ => ((integrable_h1c_mul L u f 0 j.succ).add
      (integrable_h1c_mul L u f j.succ 0)).const_mul _]
    exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
  rw [← sub_eq_iff_eq_add, h1AnisoBilin_one_eq, bilin_iso_eq, e,
    ← integral_sub (integrable_gradDot L _ _) hI]
  refine integral_congr_ae ?_
  filter_upwards [h1c_h1MulSmooth_ae L h.contDiff u, h1c_h1MulSmooth_ae L (h.inv_contDiff hm) f,
    hf, ae_supNorm3_lt L] with x h1 h2 h3 h4
  have hs := h.ne_zero hm x
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1.2, h2.2, gradVec_inv h.contDiff (h.ne_zero hm), h.sq]
  rcases lt_or_ge (supNorm3 x) σ with hx | hx
  · rw [h3 hx, h3 hx]; ring
  · rw [h.grad x hx h4 j]
    field_simp
    ring

/-- The same identity for the solution with input `g`, in terms of the boundary pairing. -/
theorem bilin_mul_lift (hL : 0 < L) (hc : 0 < c) (hm : 0 < m) (h : AffineLayer L σ m A γ s a l)
    (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) (g : H1Box3 L) {f : H1Box3 L}
    (hf : LayerSupported σ f) :
    h1AnisoBilin L (fun _ => 1) (h1MulSmooth L h.contDiff
        (weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) g)) f =
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) g
        (h1MulSmooth L (h.inv_contDiff hm) f) + ∑ j, l j * bdryForm j g f := by
  rw [bilin_mul_layer hm h _ hf]
  unfold weakAnisoDtNPairing
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← sub_eq_zero, ← bdryForm_sub_left, bdryForm_comm]
  exact bdryForm_eq_zero hL j f (weakAnisoDirichletLift_sub_mem hL hc _ _ g)

theorem abs_pairing_le (hL : 0 < L) (hc : 0 < c) (hγ : Continuous γ)
    (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) (g f : H1Box3 L) :
    |weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) g f| ≤
      C * (C / c) * ‖g‖ * ‖f‖ := by
  have hC : 0 < C := hc.trans_le ((hb 0).1.trans (hb 0).2)
  refine (abs_h1AnisoBilin_le hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) _ _).trans ?_
  have h1 := weakAnisoDirichletLift_grad_le hL hc (continuous_isoMat3 hγ)
    (isAnisoElliptic_isoMat3 hb) g
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (sqrt_grad_le_norm g) (by positivity))
  calc _ ≤ C * (C / c * ‖g‖) * ‖f‖ := by
        gcongr
        exact sqrt_grad_le_norm f
    _ = _ := by ring

end Layer

/-! ## Two conductivities with affine layers -/

section Pair

variable {L σ m A c C η : ℝ} (hL : 0 < L) (hc : 0 < c) {γ₁ γ₂ s₁ s₂ : R3 → ℝ}
  (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
  (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) (hs₁ : ContDiff ℝ 2 s₁) (hs₂ : ContDiff ℝ 2 s₂)
  {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}

/-- `⟨(Λ_{γ₁} - Λ_{γ₂}) g, h⟩` for `H¹` inputs. -/
def dtnGap (g h : H1Box3 L) : ℝ :=
  weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁) g h -
    weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) g h

/-- `s₁ u₁ - s₂ u₂`, where `u₁`, `u₂` are the two solutions with input `g`. -/
def mulDiff (g : H1Box3 L) : H1Box3 L :=
  h1MulSmooth L hs₁ (weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ₁)
      (isAnisoElliptic_isoMat3 hb₁) g) -
    h1MulSmooth L hs₂ (weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ₂)
      (isAnisoElliptic_isoMat3 hb₂) g)

/-- `(s₁ - s₂) g`, the boundary values of `s₁ u₁ - s₂ u₂`. -/
def traceDiff (g : H1Box3 L) : H1Box3 L := h1MulSmooth L hs₁ g - h1MulSmooth L hs₂ g

theorem mulDiff_sub_mem (g : H1Box3 L) :
    mulDiff hL hc hγ₁ hγ₂ hb₁ hb₂ hs₁ hs₂ g - traceDiff hs₁ hs₂ g ∈ H10Box3 L hL := by
  have h1 := h1MulSmooth_mem_H10 hL hs₁ (weakAnisoDirichletLift_sub_mem hL hc
    (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁) g)
  have h2 := h1MulSmooth_mem_H10 hL hs₂ (weakAnisoDirichletLift_sub_mem hL hc
    (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) g)
  rw [h1MulSmooth_sub] at h1 h2
  have h := Submodule.sub_mem _ h1 h2
  unfold mulDiff traceDiff
  convert h using 1
  abel

/-- Closeness of the two affine layers. -/
def LayersClose (L σ η : ℝ) (s₁ s₂ : R3 → ℝ) (l₁ l₂ : Fin 3 → ℝ) : Prop :=
  (∀ x, σ ≤ supNorm3 x → supNorm3 x < L / 2 → |s₁ x - s₂ x| ≤ η) ∧ ∀ j, |l₁ j - l₂ j| ≤ η

variable (hm : 0 < m) (h₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁)
  (h₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂)

include hL hm in
theorem bilin_mulDiff (g : H1Box3 L) {f : H1Box3 L} (hf : LayerSupported σ f) :
    h1AnisoBilin L (fun _ => 1)
        (mulDiff hL hc hγ₁ hγ₂ hb₁ hb₂ h₁.contDiff h₂.contDiff g) f =
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁) g
          (h1MulSmooth L (h₁.inv_contDiff hm) f) -
        weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) g
          (h1MulSmooth L (h₂.inv_contDiff hm) f) + ∑ j, (l₁ j - l₂ j) * bdryForm j g f := by
  unfold mulDiff
  rw [← h1AnisoBilin_one_sub_left, bilin_mul_lift hL hc hm h₁ hγ₁ hb₁ g hf,
    bilin_mul_lift hL hc hm h₂ hγ₂ hb₂ g hf]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

include hL hm in
/-- `s₁ u₁ - s₂ u₂` is harmonic in the layer. -/
theorem mulDiff_harmonic (g : H1Box3 L) {f : H1Box3 L} (hf0 : f ∈ H10Box3 L hL)
    (hf : LayerSupported σ f) :
    h1AnisoBilin L (fun _ => 1)
        (mulDiff hL hc hγ₁ hγ₂ hb₁ hb₂ h₁.contDiff h₂.contDiff g) f = 0 := by
  rw [bilin_mulDiff hL hc hγ₁ hγ₂ hb₁ hb₂ hm h₁ h₂ g hf]
  unfold weakAnisoDtNPairing
  rw [weakAnisoDirichletLift_harmonic hL hc _ _ g _ (h1MulSmooth_mem_H10 hL _ hf0),
    weakAnisoDirichletLift_harmonic hL hc _ _ g _ (h1MulSmooth_mem_H10 hL _ hf0),
    Finset.sum_eq_zero fun j _ => by rw [bdryForm_eq_zero hL j g hf0, mul_zero]]
  ring

include hm h₁ h₂ in
theorem norm_inv_sub_le (hη : 0 ≤ η) (hA : 0 ≤ A) (hcl : LayersClose L σ η s₁ s₂ l₁ l₂)
    {f : H1Box3 L} (hf : LayerSupported σ f) :
    ‖h1MulSmooth L (h₁.inv_contDiff hm) f - h1MulSmooth L (h₂.inv_contDiff hm) f‖ ≤
      3 * ((1 / m ^ 2 + 2 * A / m ^ 3) * η) * ‖f‖ := by
  refine norm_le_of_coeff (by positivity) ?_
  filter_upwards [h1c_sub_ae L (h1MulSmooth L (h₁.inv_contDiff hm) f)
    (h1MulSmooth L (h₂.inv_contDiff hm) f), h1c_h1MulSmooth_ae L (h₁.inv_contDiff hm) f,
    h1c_h1MulSmooth_ae L (h₂.inv_contDiff hm) f, hf, ae_supNorm3_lt L] with x h0 k1 k2 h3 h4
  rw [h0, k1.1, k2.1]
  simp only [h0, k1.2, k2.2]
  rcases lt_or_ge (supNorm3 x) σ with hx | hx
  · simp only [h3 hx]; simp
  have p1 := hm.trans_le (h₁.bnd x).1
  have p2 := hm.trans_le (h₂.bnd x).1
  have q1 : (s₁ x)⁻¹ ≤ 1 / m := by
    rw [one_div]; exact inv_anti₀ hm (h₁.bnd x).1
  have q2 : (s₂ x)⁻¹ ≤ 1 / m := by
    rw [one_div]; exact inv_anti₀ hm (h₂.bnd x).1
  have r1 : 0 < (s₁ x)⁻¹ := inv_pos.2 p1
  have r2 : 0 < (s₂ x)⁻¹ := inv_pos.2 p2
  have d : |(s₁ x)⁻¹ - (s₂ x)⁻¹| ≤ 1 / m ^ 2 * η := by
    have : (s₁ x)⁻¹ - (s₂ x)⁻¹ = -((s₁ x)⁻¹ * (s₂ x)⁻¹ * (s₁ x - s₂ x)) := by field_simp; ring
    rw [this, abs_neg, abs_mul, abs_of_pos (mul_pos r1 r2)]
    refine mul_le_mul ?_ (hcl.1 x hx h4) (abs_nonneg _) (by positivity)
    calc _ ≤ 1 / m * (1 / m) := mul_le_mul q1 q2 r2.le (by positivity)
      _ = _ := by ring
  have hbig : 1 / m ^ 2 * η ≤ (1 / m ^ 2 + 2 * A / m ^ 3) * η := by
    have : 0 ≤ 2 * A / m ^ 3 * η := by positivity
    linarith
  refine ⟨?_, fun j => ?_⟩
  · rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (d.trans hbig) (abs_nonneg _)
  · rw [gradVec_inv h₁.contDiff (h₁.ne_zero hm), gradVec_inv h₂.contDiff (h₂.ne_zero hm),
      h₁.grad x hx h4, h₂.grad x hx h4]
    have e : (s₁ x)⁻¹ * h1c f j.succ x + h1c f 0 x * (-l₁ j / s₁ x ^ 2) -
        ((s₂ x)⁻¹ * h1c f j.succ x + h1c f 0 x * (-l₂ j / s₂ x ^ 2)) =
        ((s₁ x)⁻¹ - (s₂ x)⁻¹) * h1c f j.succ x -
          ((l₁ j - l₂ j) * (s₁ x)⁻¹ ^ 2 +
            l₂ j * (((s₁ x)⁻¹ - (s₂ x)⁻¹) * ((s₁ x)⁻¹ + (s₂ x)⁻¹))) * h1c f 0 x := by
      field_simp; ring
    rw [e]
    have g1 : |(l₁ j - l₂ j) * (s₁ x)⁻¹ ^ 2 +
        l₂ j * (((s₁ x)⁻¹ - (s₂ x)⁻¹) * ((s₁ x)⁻¹ + (s₂ x)⁻¹))| ≤
        (1 / m ^ 2 + 2 * A / m ^ 3) * η := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos r1 2), abs_of_pos (add_pos r1 r2)]
      calc _ ≤ η * (1 / m) ^ 2 + A * (1 / m ^ 2 * η * (1 / m + 1 / m)) := by
            gcongr
            · exact hcl.2 j
            · exact h₂.slope j
        _ = _ := by field_simp; ring
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, mul_add ((1 / m ^ 2 + 2 * A / m ^ 3) * η)]
    exact add_le_add (mul_le_mul_of_nonneg_right (d.trans hbig) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right g1 (abs_nonneg _))

/-- The constant of `flux_compare`. -/
def fluxConst (m A c C : ℝ) : ℝ := C * (C / c) * (3 * (1 / m ^ 2 + 2 * A / m ^ 3)) + 6

include hL hm in
/-- **The flux of `s₁ u₁ - s₂ u₂` is the gap of the data**, up to the difference of the layers. -/
theorem flux_compare (hη : 0 ≤ η) (hA : 0 ≤ A) (hcl : LayersClose L σ η s₁ s₂ l₁ l₂)
    (g : H1Box3 L) {f : H1Box3 L} (hf : LayerSupported σ f) :
    |h1AnisoBilin L (fun _ => 1)
        (mulDiff hL hc hγ₁ hγ₂ hb₁ hb₂ h₁.contDiff h₂.contDiff g) f -
      dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ g (h1MulSmooth L (h₁.inv_contDiff hm) f)| ≤
      fluxConst m A c C * η * (‖g‖ * ‖f‖) := by
  have hC : 0 < C := hc.trans_le ((hb₁ 0).1.trans (hb₁ 0).2)
  rw [bilin_mulDiff hL hc hγ₁ hγ₂ hb₁ hb₂ hm h₁ h₂ g hf]
  set F₁ := h1MulSmooth L (h₁.inv_contDiff hm) f
  set F₂ := h1MulSmooth L (h₂.inv_contDiff hm) f
  have e : weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) g
      (F₁ - F₂) =
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) g F₁ -
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) g F₂ :=
    h1AnisoBilin_sub_right hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) _ _ _
  have h1 := abs_pairing_le hL hc hγ₂ hb₂ g (F₁ - F₂)
  have h2 := norm_inv_sub_le hm h₁ h₂ hη hA hcl hf
  have h3 : |∑ j, (l₁ j - l₂ j) * bdryForm j g f| ≤ 6 * η * (‖g‖ * ‖f‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j : Fin 3, |(l₁ j - l₂ j) * bdryForm j g f| ≤ η * (2 * (‖g‖ * ‖f‖)) := fun j => by
      rw [abs_mul]
      exact mul_le_mul (hcl.2 j) (abs_bdryForm_le j g f) (abs_nonneg _) hη
    rw [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  unfold dtnGap
  rw [show ∀ p q r t : ℝ, p - q + t - (p - r) = (r - q) + t from fun _ _ _ _ => by ring, ← e]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) h3).trans
    (le_of_eq ?_)
  unfold fluxConst
  ring

/-- In the layer `(s₁ - s₂) g` is small. -/
theorem traceDiff_layer (hcl : LayersClose L σ η s₁ s₂ l₁ l₂) (g : H1Box3 L) :
    ∀ᵐ x ∂(μBox3 L), σ ≤ supNorm3 x →
      |h1c (traceDiff h₁.contDiff h₂.contDiff g) 0 x| ≤ η * |h1c g 0 x| ∧
      ∀ j : Fin 3, |h1c (traceDiff h₁.contDiff h₂.contDiff g) j.succ x| ≤
        η * (|h1c g j.succ x| + |h1c g 0 x|) := by
  filter_upwards [h1c_sub_ae L (h1MulSmooth L h₁.contDiff g) (h1MulSmooth L h₂.contDiff g),
    h1c_h1MulSmooth_ae L h₁.contDiff g, h1c_h1MulSmooth_ae L h₂.contDiff g, ae_supNorm3_lt L]
    with x h0 k1 k2 h4 hx
  unfold traceDiff
  refine ⟨?_, fun j => ?_⟩
  · rw [h0, k1.1, k2.1, ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hcl.1 x hx h4) (abs_nonneg _)
  · rw [h0, k1.2, k2.2, h₁.grad x hx h4, h₂.grad x hx h4,
      show s₁ x * h1c g j.succ x + h1c g 0 x * l₁ j - (s₂ x * h1c g j.succ x + h1c g 0 x * l₂ j) =
        (s₁ x - s₂ x) * h1c g j.succ x + (l₁ j - l₂ j) * h1c g 0 x by ring, mul_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hcl.1 x hx h4) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hcl.2 j) (abs_nonneg _))

/-- The energy of `(s₁ - s₂) g` against test functions of the layer is small. -/
theorem abs_bilin_traceDiff_le (hη : 0 ≤ η) (hcl : LayersClose L σ η s₁ s₂ l₁ l₂) (g : H1Box3 L)
    {f : H1Box3 L} (hf : LayerSupported σ f) :
    |h1AnisoBilin L (fun _ => 1) (traceDiff h₁.contDiff h₂.contDiff g) f| ≤
      6 * η * (‖g‖ * ‖f‖) := by
  set d := traceDiff h₁.contDiff h₂.contDiff g
  have hI : ∀ i k : Fin 4, Integrable (fun x => |h1c g i x| * |h1c f k x|) (μBox3 L) :=
    fun i k => by simpa only [abs_mul] using (integrable_h1c_mul L g f i k).abs
  have hJ : ∀ j : Fin 3, Integrable (fun x => η * (|h1c g j.succ x| * |h1c f j.succ x| +
      |h1c g 0 x| * |h1c f j.succ x|)) (μBox3 L) := fun j =>
    ((hI _ _).add (hI _ _)).const_mul _
  rw [h1AnisoBilin_one_eq]
  refine abs_integral_le_integral_abs.trans ?_
  calc _ ≤ ∫ x, ∑ j : Fin 3, η * (|h1c g j.succ x| * |h1c f j.succ x| +
        |h1c g 0 x| * |h1c f j.succ x|) ∂(μBox3 L) := by
        refine integral_mono_ae (integrable_gradDot L d f).abs
          (integrable_finsetSum _ fun j _ => hJ j) ?_
        filter_upwards [traceDiff_layer h₁ h₂ hcl g, hf] with x h1 h2
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        rcases lt_or_ge (supNorm3 x) σ with hx | hx
        · rw [h2 hx]; simp
        · calc _ ≤ η * (|h1c g j.succ x| + |h1c g 0 x|) * |h1c f j.succ x| :=
                mul_le_mul_of_nonneg_right ((h1 hx).2 j) (abs_nonneg _)
            _ = _ := by ring
    _ = ∑ j : Fin 3, η * ((∫ x, |h1c g j.succ x| * |h1c f j.succ x| ∂(μBox3 L)) +
        ∫ x, |h1c g 0 x| * |h1c f j.succ x| ∂(μBox3 L)) := by
        rw [integral_finsetSum _ fun j _ => hJ j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, integral_add (hI _ _) (hI _ _)]
    _ ≤ ∑ _j : Fin 3, η * (‖g‖ * ‖f‖ + ‖g‖ * ‖f‖) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ hη
        exact add_le_add (integral_abs_h1c_mul_le _ _ _ _) (integral_abs_h1c_mul_le _ _ _ _)
    _ = _ := by simp; ring

/-- The constant of `val_mulDiff_le`. -/
def valConst (L A c C : ℝ) : ℝ := 8 * A ^ 2 * ((1 + L * (1 + C / c)) ^ 2 + 1)

/-- A priori bounds of `s₁ u₁ - s₂ u₂` and of the same function minus its boundary values. -/
theorem val_mulDiff_le (hm : 0 < m) (g : H1Box3 L) :
    ∫ x, h1c (mulDiff hL hc hγ₁ hγ₂ hb₁ hb₂ h₁.contDiff h₂.contDiff g) 0 x ^ 2 ∂(μBox3 L) ≤
        valConst L A c C * ‖g‖ ^ 2 ∧
      ∫ x, h1c (mulDiff hL hc hγ₁ hγ₂ hb₁ hb₂ h₁.contDiff h₂.contDiff g -
        traceDiff h₁.contDiff h₂.contDiff g) 0 x ^ 2 ∂(μBox3 L) ≤
        2 * valConst L A c C * ‖g‖ ^ 2 := by
  have hC : 0 < C := hc.trans_le ((hb₁ 0).1.trans (hb₁ 0).2)
  set U₁ := weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁) g
  set U₂ := weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) g
  set v := mulDiff hL hc hγ₁ hγ₂ hb₁ hb₂ h₁.contDiff h₂.contDiff g
  set d := traceDiff h₁.contDiff h₂.contDiff g
  set B := 1 + L * (1 + C / c)
  have hB : 0 ≤ B := by positivity
  have hU : ∀ {U : H1Box3 L}, √(h1ValNormSq L U) ≤ √(h1ValNormSq L g) +
      L * (1 + C / c) * √(h1GradNormSq L g) → ∫ x, h1c U 0 x ^ 2 ∂(μBox3 L) ≤ B ^ 2 * ‖g‖ ^ 2 :=
    fun {U} h => by
      rw [← h1ValNormSq_eq_h1c, ← mul_pow, ← Real.sq_sqrt
        (show 0 ≤ h1ValNormSq L U from sq_nonneg _)]
      refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.trans ?_) 2
      have h1 := mul_le_mul_of_nonneg_left (sqrt_grad_le_norm g)
        (by positivity : 0 ≤ L * (1 + C / c))
      have h2 := sqrt_val_le_norm g
      simp only [B]; linarith
  have b1 := hU (weakAnisoDirichletLift_val_le hL hc (continuous_isoMat3 hγ₁)
    (isAnisoElliptic_isoMat3 hb₁) g)
  have b2 := hU (weakAnisoDirichletLift_val_le hL hc (continuous_isoMat3 hγ₂)
    (isAnisoElliptic_isoMat3 hb₂) g)
  have b3 : ∫ x, h1c g 0 x ^ 2 ∂(μBox3 L) ≤ ‖g‖ ^ 2 := by
    have : 0 ≤ h1GradNormSq L g := sq_nonneg _
    rw [← h1ValNormSq_eq_h1c, h1_norm_sq_eq]
    linarith
  have hI : ∀ u : H1Box3 L, Integrable (fun x => h1c u 0 x ^ 2) (μBox3 L) := fun u =>
    integrable_sq_of_memLp (memLp_h1c L u 0)
  have gen : ∀ p q u w y : ℝ, |p| ≤ A → |q| ≤ A → y = p * u - q * w →
      y ^ 2 ≤ 2 * A ^ 2 * (u ^ 2 + w ^ 2) := fun p q u w y hp hq hy => by
    have h1 : p ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
    have h2 : q ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq 2
    rw [hy]
    nlinarith [sq_nonneg (p * u + q * w), mul_le_mul_of_nonneg_right h1 (sq_nonneg u),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg w)]
  have hs : ∀ x, |s₁ x| ≤ A ∧ |s₂ x| ≤ A := fun x => by
    rw [abs_of_pos (hm.trans_le (h₁.bnd x).1), abs_of_pos (hm.trans_le (h₂.bnd x).1)]
    exact ⟨(h₁.bnd x).2, (h₂.bnd x).2⟩
  have hv : ∫ x, h1c v 0 x ^ 2 ∂(μBox3 L) ≤ 4 * A ^ 2 * B ^ 2 * ‖g‖ ^ 2 := by
    calc _ ≤ ∫ x, 2 * A ^ 2 * (h1c U₁ 0 x ^ 2 + h1c U₂ 0 x ^ 2) ∂(μBox3 L) := by
          refine integral_mono_ae (hI v) (((hI _).add (hI _)).const_mul _) ?_
          filter_upwards [h1c_sub_ae L (h1MulSmooth L h₁.contDiff U₁)
            (h1MulSmooth L h₂.contDiff U₂), h1c_h1MulSmooth_ae L h₁.contDiff U₁,
            h1c_h1MulSmooth_ae L h₂.contDiff U₂] with x h0 k1 k2
          exact gen _ _ _ _ _ (hs x).1 (hs x).2 (by rw [← k1.1, ← k2.1]; exact h0 0)
      _ ≤ _ := by
          rw [integral_const_mul, integral_add (hI _) (hI _)]
          nlinarith [mul_le_mul_of_nonneg_left (add_le_add b1 b2)
            (by positivity : 0 ≤ 2 * A ^ 2)]
  have hd : ∫ x, h1c d 0 x ^ 2 ∂(μBox3 L) ≤ 4 * A ^ 2 * ‖g‖ ^ 2 := by
    calc _ ≤ ∫ x, 2 * A ^ 2 * (h1c g 0 x ^ 2 + h1c g 0 x ^ 2) ∂(μBox3 L) := by
          refine integral_mono_ae (hI d) (((hI _).add (hI _)).const_mul _) ?_
          filter_upwards [h1c_sub_ae L (h1MulSmooth L h₁.contDiff g)
            (h1MulSmooth L h₂.contDiff g), h1c_h1MulSmooth_ae L h₁.contDiff g,
            h1c_h1MulSmooth_ae L h₂.contDiff g] with x h0 k1 k2
          exact gen _ _ _ _ _ (hs x).1 (hs x).2 (by rw [← k1.1, ← k2.1]; exact h0 0)
      _ ≤ _ := by
          rw [integral_const_mul, integral_add (hI _) (hI _)]
          nlinarith [mul_le_mul_of_nonneg_left (add_le_add b3 b3)
            (by positivity : 0 ≤ 2 * A ^ 2)]
  have hg2 := sq_nonneg ‖g‖
  have hnn : 0 ≤ A ^ 2 * B ^ 2 * ‖g‖ ^ 2 := by positivity
  have hnn2 : 0 ≤ A ^ 2 * ‖g‖ ^ 2 := by positivity
  unfold valConst
  refine ⟨hv.trans (by nlinarith), ?_⟩
  calc _ ≤ ∫ x, (2 * h1c v 0 x ^ 2 + 2 * h1c d 0 x ^ 2) ∂(μBox3 L) := by
        refine integral_mono_ae (hI _) (((hI _).const_mul _).add ((hI _).const_mul _)) ?_
        filter_upwards [h1c_sub_ae L v d] with x h0
        simp only [h0]
        nlinarith [sq_nonneg (h1c v 0 x + h1c d 0 x)]
    _ ≤ _ := by
        rw [integral_add ((hI _).const_mul _) ((hI _).const_mul _), integral_const_mul,
          integral_const_mul]
        nlinarith

end Pair

/-! ## Energy up to the boundary -/

/-- The collar cutoff: `0` for `‖x‖_∞ ≤ a`, `1` for `‖x‖_∞ ≥ b`. -/
def collarCut (a b : ℝ) (x : R3) : ℝ := 1 - psiCut a b x

theorem contDiff_collarCut (a b : ℝ) : ContDiff ℝ 2 (collarCut a b) :=
  contDiff_const.sub (contDiff_two_of_top (contDiff_psiCut a b))

theorem gradVec_collarCut (a b : ℝ) (x : R3) (j : Fin 3) :
    gradVec (collarCut a b) x j = -gradVec (psiCut a b) x j :=
  gradVec_const_sub (psiCut a b) x j

theorem abs_gradVec_collarCut_le {a b : ℝ} (hab : a < b) (x : R3) (j : Fin 3) :
    |gradVec (collarCut a b) x j| ≤ psiSlope a b := by
  rw [gradVec_collarCut, abs_neg]; exact abs_gradVec_psiCut_le hab x j

theorem collarCut_core {a b : ℝ} (hab : a < b) {x : R3} (hx : supNorm3 x < a) :
    collarCut a b x = 0 ∧ ∀ j : Fin 3, gradVec (collarCut a b) x j = 0 := by
  obtain ⟨h1, h2⟩ := psiCut_inner hab hx
  exact ⟨by rw [collarCut, h1, sub_self], fun j => by rw [gradVec_collarCut, h2, neg_zero]⟩

theorem collarCut_eq_one {a b : ℝ} (hab : a < b) {x : R3} (hx : b ≤ supNorm3 x) :
    collarCut a b x = 1 := by rw [collarCut, psiCut_eq_zero hab hx, sub_zero]

theorem abs_collarCut_le {a b : ℝ} (x : R3) : |collarCut a b x| ≤ 1 := by
  have h : 0 ≤ psiCut a b x ∧ psiCut a b x ≤ 1 := by
    have h0 : 0 ≤ psiCut a b x := by
      unfold psiCut cube3
      exact mul_nonneg (mul_nonneg (cut1_nonneg _ _ _) (cut1_nonneg _ _ _)) (cut1_nonneg _ _ _)
    exact ⟨h0, (le_abs_self _).trans (abs_cube3_le_one (abs_cut1_le_one a b) x)⟩
  rw [collarCut, abs_le]; constructor <;> linarith [h.1, h.2]

/-- The pointwise inequality behind `collar_energy`, for one derivative. -/
theorem energy_young {χ t v₀ v₁ d₀ d₁ : ℝ} (hχ : χ ^ 2 ≤ 1) :
    (1 / 2) * (χ ^ 2 * v₁ ^ 2) ≤
      v₁ * (χ * (χ * (v₁ - d₁) + (v₀ - d₀) * t) + χ * (v₀ - d₀) * t) +
        (d₁ ^ 2 + 8 * (t ^ 2 * (v₀ ^ 2 + d₀ ^ 2))) := by
  have p1 := sq_nonneg (χ * v₁ / 2 - χ * d₁)
  have p2 := sq_nonneg (χ * v₁ / 2 + 2 * t * (v₀ - d₀))
  have p3 := mul_le_mul_of_nonneg_right hχ (sq_nonneg d₁)
  have p4 := mul_nonneg (sq_nonneg t) (sq_nonneg (v₀ + d₀))
  linarith

/-- The pointwise inequality behind `collar_energy`, summed over the three derivatives. -/
theorem energy_sum {χ S η I g₀ : ℝ} {v X d g W : Fin 3 → ℝ}
    (h1 : ∀ j, (1 / 2) * (χ ^ 2 * v j ^ 2) ≤ X j + (d j ^ 2 + 8 * W j))
    (h2 : ∀ j, d j ^ 2 ≤ η ^ 2 * (2 * g j ^ 2 + 2 * g₀ ^ 2))
    (h3 : ∀ j, W j ≤ S ^ 2 * (I + η ^ 2 * g₀ ^ 2)) :
    (1 / 2) * (χ ^ 2 * ∑ j, v j ^ 2) -
      ((6 + 24 * S ^ 2) * η ^ 2 * (g₀ ^ 2 + ∑ j, g j ^ 2) + 24 * S ^ 2 * I) ≤ ∑ j, X j := by
  have q : ∀ j, 0 ≤ η ^ 2 * g j ^ 2 := fun j => by positivity
  have q' : ∀ j, 0 ≤ S ^ 2 * η ^ 2 * g j ^ 2 := fun j => by positivity
  simp only [Fin.sum_univ_three]
  linarith [h1 0, h1 1, h1 2, h2 0, h2 1, h2 2, h3 0, h3 1, h3 2, q 0, q 1, q 2, q' 0, q' 1, q' 2]

/-- **Energy up to the boundary.** `v` is harmonic in the layer, and its boundary values are those
of `d`, which is small in the layer. Then the energy of `v` in the collar `{‖x‖_∞ ≥ b}` is
controlled by the size of `v` on the frame `a ≤ ‖x‖_∞ ≤ b` inside the box. -/
theorem collar_energy {L σ a b η : ℝ} (hL : 0 < L) (ha : σ ≤ a) (hab : a < b)
    {v d g : H1Box3 L} (hvd : v - d ∈ H10Box3 L hL)
    (harm : ∀ f ∈ H10Box3 L hL, LayerSupported σ f → h1AnisoBilin L (fun _ => 1) v f = 0)
    (hd : ∀ᵐ x ∂(μBox3 L), σ ≤ supNorm3 x → |h1c d 0 x| ≤ η * |h1c g 0 x| ∧
      ∀ j : Fin 3, |h1c d j.succ x| ≤ η * (|h1c g j.succ x| + |h1c g 0 x|)) :
    ∫ x, collarCut a b x ^ 2 * ∑ j : Fin 3, h1c v j.succ x ^ 2 ∂(μBox3 L) ≤
      (12 + 48 * psiSlope a b ^ 2) * η ^ 2 * ‖g‖ ^ 2 +
        48 * psiSlope a b ^ 2 * ∫ x in frameSet a b, h1c v 0 x ^ 2 ∂(μBox3 L) := by
  set χ := collarCut a b
  set S := psiSlope a b
  have hχ := contDiff_collarCut a b
  set w := v - d with hw
  set f := h1MulSmooth L hχ (h1MulSmooth L hχ w)
  have hf : LayerSupported σ f := by
    filter_upwards [h1c_h1MulSmooth_ae L hχ (h1MulSmooth L hχ w), h1c_h1MulSmooth_ae L hχ w]
      with x h1 h2 hx k
    obtain ⟨k1, k2⟩ := collarCut_core hab (hx.trans_le ha)
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [h1.1, k1, zero_mul]
    · rw [h1.2, k1, k2]; ring
  have h0 := harm f (h1MulSmooth_mem_H10 hL hχ (h1MulSmooth_mem_H10 hL hχ hvd)) hf
  have hχc : Continuous χ := hχ.continuous
  have hm : ∀ k, AEStronglyMeasurable (h1c v k) (μBox3 L) := fun k =>
    (memLp_h1c L v k).aestronglyMeasurable
  have hI1 : Integrable (fun x => χ x ^ 2 * ∑ j : Fin 3, h1c v j.succ x ^ 2) (μBox3 L) := by
    refine Integrable.mono' (integrable_gradDot L v v) ?_ (Eventually.of_forall fun x => ?_)
    · exact (hχc.aestronglyMeasurable.pow 2).mul
        (Finset.aestronglyMeasurable_fun_sum _ fun (j : Fin 3) _ => (hm j.succ).pow 2)
    · have hs : 0 ≤ ∑ j : Fin 3, h1c v j.succ x ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      have hz : χ x ^ 2 ≤ 1 := by
        have := abs_collarCut_le (a := a) (b := b) x
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hs)]
      simp only [← sq]
      exact mul_le_of_le_one_left hs hz
  have hF := measurableSet_frameSet a b
  have hI2 : Integrable ((frameSet a b).indicator fun x => h1c v 0 x ^ 2) (μBox3 L) :=
    (integrable_sq_of_memLp (memLp_h1c L v 0)).indicator hF
  have hIg := integrable_norm_sq g
  have key : ∫ x, ((1 / 2) * (χ x ^ 2 * ∑ j : Fin 3, h1c v j.succ x ^ 2) -
      ((6 + 24 * S ^ 2) * η ^ 2 * (h1c g 0 x ^ 2 + ∑ j : Fin 3, h1c g j.succ x ^ 2) +
        24 * S ^ 2 * (frameSet a b).indicator (fun x => h1c v 0 x ^ 2) x)) ∂(μBox3 L) ≤ 0 := by
    rw [← h0, h1AnisoBilin_one_eq]
    refine integral_mono_ae ((hI1.const_mul _).sub ((hIg.const_mul _).add (hI2.const_mul _)))
      (integrable_gradDot L _ _) ?_
    filter_upwards [h1c_h1MulSmooth_ae L hχ (h1MulSmooth L hχ w), h1c_h1MulSmooth_ae L hχ w,
      h1c_sub_ae L v d, hd] with x h1 h2 h3 h4
    have hN : 0 ≤ h1c g 0 x ^ 2 + ∑ j : Fin 3, h1c g j.succ x ^ 2 :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have hind : 0 ≤ (frameSet a b).indicator (fun x => h1c v 0 x ^ 2) x :=
      indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hfj : ∀ j : Fin 3, h1c f j.succ x = χ x * (χ x * (h1c v j.succ x - h1c d j.succ x) +
        (h1c v 0 x - h1c d 0 x) * gradVec χ x j) +
          χ x * (h1c v 0 x - h1c d 0 x) * gradVec χ x j := fun j => by
      rw [h1.2, h2.1, h2.2, h3, h3]
    rcases lt_or_ge (supNorm3 x) a with hx | hx
    · obtain ⟨k1, k2⟩ := collarCut_core hab hx
      have hX : ∑ j : Fin 3, h1c v j.succ x * h1c f j.succ x = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hfj, show χ x = 0 from k1]; ring
      rw [hX, show χ x = 0 from k1]
      have : 0 ≤ (6 + 24 * S ^ 2) * η ^ 2 * (h1c g 0 x ^ 2 + ∑ j : Fin 3, h1c g j.succ x ^ 2) +
        24 * S ^ 2 * (frameSet a b).indicator (fun x => h1c v 0 x ^ 2) x := by positivity
      linarith
    obtain ⟨d0, dj⟩ := h4 (ha.trans hx)
    have hg0 : h1c d 0 x ^ 2 ≤ η ^ 2 * h1c g 0 x ^ 2 := by
      rw [← sq_abs, ← sq_abs (h1c g 0 x), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) d0 2
    have hgj : ∀ j : Fin 3, h1c d j.succ x ^ 2 ≤
        η ^ 2 * (2 * h1c g j.succ x ^ 2 + 2 * h1c g 0 x ^ 2) := fun j => by
      rw [← sq_abs, ← sq_abs (h1c g 0 x), ← sq_abs (h1c g j.succ x)]
      refine (pow_le_pow_left₀ (abs_nonneg _) (dj j) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (|h1c g j.succ x| - |h1c g 0 x|)]) (sq_nonneg η)
    have hχ1 : χ x ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_collarCut_le x)
    -- the cutoff's gradient lives on the frame
    have hS2 : ∀ j : Fin 3, gradVec χ x j ^ 2 * (h1c v 0 x ^ 2 + h1c d 0 x ^ 2) ≤
        S ^ 2 * ((frameSet a b).indicator (fun x => h1c v 0 x ^ 2) x + η ^ 2 * h1c g 0 x ^ 2) :=
      fun j => by
      by_cases hz : gradVec χ x j = 0
      · rw [hz]
        have : 0 ≤ S ^ 2 * ((frameSet a b).indicator (fun x => h1c v 0 x ^ 2) x +
          η ^ 2 * h1c g 0 x ^ 2) := by positivity
        simpa using this
      · have hx' : x ∈ frameSet a b := mem_frameSet_of_gradVec_psiCut_ne hab (j := j) fun h =>
          hz (by simp only [χ, gradVec_collarCut, h, neg_zero])
        rw [indicator_of_mem hx']
        have : gradVec χ x j ^ 2 ≤ S ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_gradVec_collarCut_le hab x j) 2
        exact mul_le_mul this (add_le_add le_rfl hg0) (by positivity) (sq_nonneg _)
    refine energy_sum (d := fun j => h1c d j.succ x)
      (W := fun j => gradVec χ x j ^ 2 * (h1c v 0 x ^ 2 + h1c d 0 x ^ 2)) (fun j => ?_) hgj hS2
    rw [hfj]
    exact energy_young hχ1
  have hI3 : Integrable (fun x => (6 + 24 * S ^ 2) * η ^ 2 *
      (h1c g 0 x ^ 2 + ∑ j : Fin 3, h1c g j.succ x ^ 2) +
        24 * S ^ 2 * (frameSet a b).indicator (fun x => h1c v 0 x ^ 2) x) (μBox3 L) :=
    (hIg.const_mul _).add (hI2.const_mul _)
  rw [integral_sub (hI1.const_mul _) hI3,
    integral_add (hIg.const_mul _) (hI2.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, ← norm_sq_eq_integral, integral_indicator hF] at key
  linarith

/-- The energy pairing against a function of the collar only sees the energy in the collar. -/
theorem abs_bilin_collar_le {L a b : ℝ} (hab : a < b) (v : H1Box3 L) {f : H1Box3 L}
    (hf : LayerSupported b f) :
    |h1AnisoBilin L (fun _ => 1) v f| ≤
      3 * √(∫ x, collarCut a b x ^ 2 * ∑ j : Fin 3, h1c v j.succ x ^ 2 ∂(μBox3 L)) * ‖f‖ := by
  set χ := collarCut a b
  have hχc : Continuous χ := (contDiff_collarCut a b).continuous
  have hmem : ∀ j : Fin 3, MemLp (fun x => χ x * h1c v j.succ x) 2 (μBox3 L) := fun j =>
    (memLp_h1c L v j.succ).of_le
      (hχc.aestronglyMeasurable.mul (memLp_h1c L v j.succ).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (abs_collarCut_le x))
  have hsq : ∀ j : Fin 3, Integrable (fun x => (χ x * h1c v j.succ x) ^ 2) (μBox3 L) := fun j =>
    integrable_sq_of_memLp (hmem j)
  have hsum : ∫ x, χ x ^ 2 * ∑ j : Fin 3, h1c v j.succ x ^ 2 ∂(μBox3 L) =
      ∫ x, ∑ j : Fin 3, (χ x * h1c v j.succ x) ^ 2 ∂(μBox3 L) :=
    integral_congr_ae (ae_of_all _ fun x => by simp only [Finset.mul_sum, mul_pow])
  have hle : ∀ j : Fin 3, √(∫ x, (χ x * h1c v j.succ x) ^ 2 ∂(μBox3 L)) ≤
      √(∫ x, χ x ^ 2 * ∑ j : Fin 3, h1c v j.succ x ^ 2 ∂(μBox3 L)) := fun j => by
    rw [hsum]
    refine Real.sqrt_le_sqrt (integral_mono (hsq j) (integrable_finsetSum _ fun i _ => hsq i)
      fun x => ?_)
    exact Finset.single_le_sum (f := fun i : Fin 3 => (χ x * h1c v i.succ x) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have hfn : ∀ j : Fin 3, √(∫ x, h1c f j.succ x ^ 2 ∂(μBox3 L)) ≤ ‖f‖ := fun j =>
    (Real.sqrt_le_sqrt (integral_h1c_succ_sq_le L f j)).trans (sqrt_grad_le_norm f)
  have hint : ∀ j : Fin 3, Integrable (fun x => χ x * h1c v j.succ x * h1c f j.succ x)
      (μBox3 L) := fun j => (hmem j).integrable_mul (memLp_h1c L f j.succ)
  have e : h1AnisoBilin L (fun _ => 1) v f =
      ∑ j : Fin 3, ∫ x, χ x * h1c v j.succ x * h1c f j.succ x ∂(μBox3 L) := by
    rw [h1AnisoBilin_one_eq, ← integral_finsetSum _ fun j _ => hint j]
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_or_ge (supNorm3 x) b with h | h
    · rw [hx h]; ring
    · rw [show χ x = 1 from collarCut_eq_one hab h, one_mul]
  have hj : ∀ j : Fin 3, |∫ x, χ x * h1c v j.succ x * h1c f j.succ x ∂(μBox3 L)| ≤
      √(∫ x, χ x ^ 2 * ∑ j : Fin 3, h1c v j.succ x ^ 2 ∂(μBox3 L)) * ‖f‖ := fun j => by
    refine abs_integral_le_integral_abs.trans ?_
    simp only [abs_mul (χ _ * _)]
    exact (integral_abs_mul_le_sqrt _ (hmem j) (memLp_h1c L f j.succ)).trans
      (mul_le_mul (hle j) (hfn j) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Fin.sum_univ_three]
  linarith [hj 0, hj 1, hj 2]

/-- **From a frame inside the box to all boundary data.** If `s₁ u₁ - s₂ u₂` is small on a frame
inside the box, for the input `g`, then `⟨(Λ_{γ₁} - Λ_{γ₂}) g, h⟩` is small for every `h`. -/
theorem abs_dtnGap_le_of_frame {L σ m A c C η a b b' : ℝ} (hL : 0 < L) (hc : 0 < c)
    {γ₁ γ₂ s₁ s₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) {a₁ a₂ : ℝ}
    {l₁ l₂ : Fin 3 → ℝ} (hm : 0 < m) (h₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁)
    (h₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂) (hη : 0 ≤ η) (hA : 0 ≤ A)
    (hcl : LayersClose L σ η s₁ s₂ l₁ l₂) (ha0 : 0 ≤ a) (ha : σ ≤ a) (hab : a < b) (hbb : b < b')
    (hbL : b' ≤ L / 2) (g : H1Box3 L) {Φ : ℝ}
    (hΦ : ∫ x in frameSet a b,
      h1c (mulDiff hL hc hγ₁ hγ₂ hb₁ hb₂ h₁.contDiff h₂.contDiff g) 0 x ^ 2 ∂(μBox3 L) ≤ Φ)
    {h : R3 → ℝ} (hh : ContDiff ℝ 2 h) :
    |dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ g (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      (3 * √((12 + 48 * psiSlope a b ^ 2) * η ^ 2 * ‖g‖ ^ 2 + 48 * psiSlope a b ^ 2 * Φ) +
        fluxConst m A c C * η * ‖g‖) * (3 * (A * (1 + psiSlope b b'))) *
        ‖embH1 L hL h (hh.of_le (by norm_num))‖ := by
  set H := embH1 L hL h (hh.of_le (by norm_num))
  set v := mulDiff hL hc hγ₁ hγ₂ hb₁ hb₂ h₁.contDiff h₂.contDiff g
  have hχ := contDiff_collarCut b b'
  have hσb : σ ≤ b := ha.trans hab.le
  have hS := psiSlope_nonneg hbb
  set f := h1MulSmooth L hχ (h1MulSmooth L h₁.contDiff H)
  have hf : LayerSupported b f := by
    filter_upwards [h1c_h1MulSmooth_ae L hχ (h1MulSmooth L h₁.contDiff H)] with x h1 hx k
    obtain ⟨k1, k2⟩ := collarCut_core hbb hx
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [h1.1, k1, zero_mul]
    · rw [h1.2, k1, k2]; ring
  have hf' : LayerSupported σ f := hf.mono fun x hx h => hx (h.trans_le hσb)
  -- dividing by `s₁` again leaves the cutoff
  have e1 : h1MulSmooth L (h₁.inv_contDiff hm) f = h1MulSmooth L hχ H := by
    refine h1_ext ?_
    filter_upwards [h1c_h1MulSmooth_ae L (h₁.inv_contDiff hm) f,
      h1c_h1MulSmooth_ae L hχ (h1MulSmooth L h₁.contDiff H), h1c_h1MulSmooth_ae L h₁.contDiff H,
      h1c_h1MulSmooth_ae L hχ H] with x k1 k2 k3 k4
    have hs := h₁.ne_zero hm x
    refine ⟨?_, fun j => ?_⟩
    · rw [k1.1, k2.1, k3.1, k4.1]; field_simp
    · rw [k1.2, k2.2, k2.1, k3.2, k3.1, k4.2, gradVec_inv h₁.contDiff (h₁.ne_zero hm)]
      field_simp; ring
  -- and the cutoff does not change the boundary values
  have hψ : ContDiff ℝ 2 (psiCut b b') := contDiff_two_of_top (contDiff_psiCut b b')
  have hz : h1MulSmooth L hψ H ∈ H10Box3 L hL := by
    rw [h1MulSmooth_embH1 hL hψ]
    exact embH1_mem_H10Box3 hL (hψ.mul hh) fun j y hy => by
      obtain ⟨h1, h2⟩ := vanishesBoxBdryR_psiCut (ha0.trans hab.le) hbb hbL j y hy
      simp [h1, h2]
  have e2 : h1MulSmooth L hχ H = H - h1MulSmooth L hψ H := by
    refine h1_ext ?_
    filter_upwards [h1c_h1MulSmooth_ae L hχ H, h1c_h1MulSmooth_ae L hψ H,
      h1c_sub_ae L H (h1MulSmooth L hψ H)] with x k1 k2 k3
    refine ⟨?_, fun j => ?_⟩
    · rw [k1.1, k3, k2.1, collarCut]; ring
    · rw [k1.2, k3, k2.2, gradVec_collarCut, collarCut]; ring
  have e3 : dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ g (h1MulSmooth L (h₁.inv_contDiff hm) f) =
      dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ g H := by
    rw [e1, e2]
    unfold dtnGap weakAnisoDtNPairing
    rw [h1AnisoBilin_sub_right hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁),
      h1AnisoBilin_sub_right hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂),
      weakAnisoDirichletLift_harmonic hL hc _ _ g _ hz,
      weakAnisoDirichletLift_harmonic hL hc _ _ g _ hz]
    ring
  have hfn : ‖f‖ ≤ 3 * (A * (1 + psiSlope b b')) * ‖H‖ := by
    refine norm_le_of_coeff (by positivity) ?_
    filter_upwards [h1c_h1MulSmooth_ae L hχ (h1MulSmooth L h₁.contDiff H),
      h1c_h1MulSmooth_ae L h₁.contDiff H, ae_supNorm3_lt L] with x k2 k3 k5
    have hsA : |s₁ x| ≤ A := by
      rw [abs_of_pos (hm.trans_le (h₁.bnd x).1)]; exact (h₁.bnd x).2
    have hχ1 := abs_collarCut_le (a := b) (b := b') x
    have hAA : A ≤ A * (1 + psiSlope b b') := le_mul_of_one_le_right hA (by linarith)
    refine ⟨?_, fun j => ?_⟩
    · rw [k2.1, k3.1, abs_mul, abs_mul]
      calc _ ≤ 1 * (A * |h1c H 0 x|) := by gcongr
        _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hAA (abs_nonneg _)
    · rw [k2.2, k3.2, k3.1]
      rcases lt_or_ge (supNorm3 x) b with hx | hx
      · obtain ⟨z1, z2⟩ := collarCut_core hbb hx
        rw [z1, z2]
        have : 0 ≤ A * (1 + psiSlope b b') * (|h1c H j.succ x| + |h1c H 0 x|) := by positivity
        simpa using this
      · rw [h₁.grad x (hσb.trans hx) k5]
        have g1 := abs_gradVec_collarCut_le hbb x j
        calc _ ≤ |collarCut b b' x| * (|s₁ x| * |h1c H j.succ x| + |h1c H 0 x| * |l₁ j|) +
              |s₁ x| * |h1c H 0 x| * |gradVec (collarCut b b') x j| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul (s₁ x * _), abs_mul (s₁ x)]
              gcongr
              refine (abs_add_le _ _).trans (le_of_eq ?_)
              rw [abs_mul, abs_mul]
          _ ≤ 1 * (A * |h1c H j.succ x| + |h1c H 0 x| * A) +
              A * |h1c H 0 x| * psiSlope b b' := by
              gcongr
              exact h₁.slope j
          _ ≤ _ := by
              have : 0 ≤ A * psiSlope b b' * |h1c H j.succ x| := by positivity
              linarith
  have h1 := flux_compare hL hc hγ₁ hγ₂ hb₁ hb₂ hm h₁ h₂ hη hA hcl g hf'
  rw [e3] at h1
  have h2 := abs_bilin_collar_le hab v hf
  have h3 := collar_energy hL ha hab
    (mulDiff_sub_mem hL hc hγ₁ hγ₂ hb₁ hb₂ h₁.contDiff h₂.contDiff g)
    (fun f hf0 hf => mulDiff_harmonic hL hc hγ₁ hγ₂ hb₁ hb₂ hm h₁ h₂ g hf0 hf)
    (traceDiff_layer h₁ h₂ hcl g)
  have h4 : √(∫ x, collarCut a b x ^ 2 * ∑ j : Fin 3, h1c v j.succ x ^ 2 ∂(μBox3 L)) ≤
      √((12 + 48 * psiSlope a b ^ 2) * η ^ 2 * ‖g‖ ^ 2 + 48 * psiSlope a b ^ 2 * Φ) :=
    Real.sqrt_le_sqrt (h3.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hΦ (by positivity))))
  have hC : 0 < C := hc.trans_le ((hb₁ 0).1.trans (hb₁ 0).2)
  have hfc : 0 ≤ fluxConst m A c C := by unfold fluxConst; positivity
  have h5 : |dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ g H| ≤
      |h1AnisoBilin L (fun _ => 1) v f| + fluxConst m A c C * η * (‖g‖ * ‖f‖) := by
    have := abs_le.1 h1
    have h6 := abs_le.1 (le_refl |h1AnisoBilin L (fun _ => 1) v f|)
    rw [abs_le]; constructor <;> linarith [this.1, this.2, h6.1, h6.2]
  calc _ ≤ _ := h5
    _ ≤ 3 * √((12 + 48 * psiSlope a b ^ 2) * η ^ 2 * ‖g‖ ^ 2 + 48 * psiSlope a b ^ 2 * Φ) *
          ‖f‖ + fluxConst m A c C * η * (‖g‖ * ‖f‖) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = (3 * √((12 + 48 * psiSlope a b ^ 2) * η ^ 2 * ‖g‖ ^ 2 + 48 * psiSlope a b ^ 2 * Φ) +
        fluxConst m A c C * η * ‖g‖) * ‖f‖ := by ring
    _ ≤ _ := by
        rw [mul_assoc _ (3 * _) _]
        exact mul_le_mul_of_nonneg_left hfn (by positivity)

/-! ## Smallness on a frame from one small patch -/

/-- `frame_small` with a weaker hypothesis: harmonicity is only needed against test functions that
vanish, with their gradient, in the core. For an affine layer that is all there is, since the flux
of `s₁ u₁ - s₂ u₂` around the core need not vanish. -/
theorem frame_small_of_layer {L σ ρ : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hρ : 0 < ρ)
    (h40 : 40 * ρ ≤ L / 2 - σ) {v : H1Box3 L}
    (harm : ∀ φ : R3 → ℝ, ∀ hφ : ContDiff ℝ ∞ φ, VanishesBoxBdryR L φ →
      (∀ x, supNorm3 x < σ → φ x = 0 ∧ ∀ j : Fin 3, gradVec φ x j = 0) →
      h1AnisoBilin L (fun _ => 1) v (embH1 L hL φ (contDiff_one_of_top hφ)) = 0)
    {V : ℝ} (hV : ‖h1ValLp L v‖ ^ 2 ≤ V) {z : R3} (hz : z ∈ frameSet (σ + 9 * ρ) (L / 2 - 9 * ρ))
    {δ : ℝ} (hδ : 0 ≤ δ) (h0 : ∫ y in closedBall z ρ, h1c v 0 y ^ 2 ≤ δ) {N : ℕ}
    (hN : 2 * L ≤ N * ρ) :
    ∫ x in frameSet (σ + 10 * ρ) (L / 2 - 10 * ρ), h1c v 0 x ^ 2 ≤
      ((gridN (L / 2 - 10 * ρ) ρ + 1) ^ 3 : ℕ) *
        ((δ ^ (chainExponent ^ (4 * N)) * V ^ (1 - chainExponent ^ (4 * N))) ^
          (chainExponent ^ (4 * N)) * V ^ (1 - chainExponent ^ (4 * N))) := by
  have hV0 : 0 ≤ V := (sq_nonneg _).trans hV
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hN; norm_num at hN; linarith
    · exact h
  have hrep : ∀ x ∈ frameSet (σ + 9 * ρ) (L / 2 - 9 * ρ), ∃ U : R3 → ℝ, ContDiff ℝ ∞ U ∧
      (∀ y ∈ ball x (4 * ρ), Δ U y = 0) ∧
        ∀ᵐ y ∂(volume.restrict (ball x (4 * ρ))), h1c v 0 y = U y := fun x hx => by
    obtain ⟨h1, h2⟩ := hx
    have hball : closedBall x (8 * ρ) ⊆ boxSetND b3 L := closedBall_subset_box (by linarith)
    obtain ⟨U, hU, hΔ, hae⟩ := exists_smooth_harmonic_rep_ball hL v (by positivity) hball
      (fun φ hφ hsupp => harm φ hφ (vanishesBoxBdryR_of_tsupport hL hball hsupp)
        fun y hy => by
          have hyn : y ∉ tsupport φ := fun h => by
            have := (supNorm3_mem_ball (hsupp h)).1
            linarith
          have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hyn
          exact ⟨hev.self_of_nhds, gradVec_eq_zero_of_eventuallyEq hev⟩)
    have h84 : 8 * ρ / 2 = 4 * ρ := by ring
    rw [h84] at hΔ hae
    exact ⟨U, hU, hΔ, hae.mono fun _ h => h.symm⟩
  have hbig : ∀ x ∈ frameSet (σ + 9 * ρ) (L / 2 - 9 * ρ),
      ∫ y in closedBall x (3 * ρ), h1c v 0 y ^ 2 ≤ V := fun x hx =>
    (setIntegral_sq_le_of_subset_box v measurableSet_closedBall
      (closedBall_subset_box (by linarith [hx.2]))).trans hV
  have hfront := front_of_frame hN0 hρ hV0 hδ (by linarith) (by linarith) hrep hbig hz h0
  have e1 : σ + 10 * ρ - ρ = σ + 9 * ρ := by ring
  have e2 : L / 2 - 10 * ρ + ρ = L / 2 - 9 * ρ := by ring
  exact setIntegral_frameSet_sq_le_of_front (a' := σ + 10 * ρ) (b' := L / 2 - 10 * ρ) hN0 hρ hV0
    (by positivity) (by linarith) (by rw [e2]; linarith) (by rw [e1, e2]; exact hrep)
    (by rw [e1, e2]; exact hbig) (by rw [e2]; exact hfront)

/-- Dividing a test function of a small boundary ball by `s = √γ` gives a test function of the
same ball: there `s` agrees, inside the box, with a positive affine function. -/
theorem exists_div_test {L σ m A r : ℝ} (hL : 0 < L) (hm : 0 < m) (hσ : σ ≤ L / 2)
    {γ s : R3 → ℝ} {a : ℝ} {l : Fin 3 → ℝ} (h : AffineLayer L σ m A γ s a l) {p : R3}
    (hp : IsBoxBdryPoint L p) (hrm : 6 * (A * r) ≤ m) (hrσ : r ≤ L / 2 - σ) {φ : R3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ ball p r) :
    ∃ (φ' : R3 → ℝ) (hφ' : ContDiff ℝ ∞ φ'), tsupport φ' ⊆ ball p r ∧
      h1MulSmooth L (h.inv_contDiff hm) (embH1 L hL φ (contDiff_one_of_top hφ)) =
        embH1 L hL φ' (contDiff_one_of_top hφ') := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (h.slope 0)
  obtain ⟨hpb, k, hk⟩ := hp
  have hpσ : supNorm3 p = L / 2 := by
    obtain ⟨i, hi⟩ := exists_abs_eq_supNorm3 p
    exact le_antisymm (hi ▸ hpb i) (hk ▸ abs_le_supNorm3 p k)
  let q : R3 → ℝ := fun x => a + ∑ j, l j * x j
  have hq : ContDiff ℝ ∞ q := by fun_prop
  have hqp : m ≤ q p := by
    change m ≤ a + ∑ j, l j * p j
    rw [← h.eq p (by rw [hpσ]; exact hσ) hpσ.le]; exact (h.bnd p).1
  have hqx : ∀ x ∈ ball p r, 0 < q x := fun x hx => by
    have e : q x = q p + ∑ j, l j * (x - p) j := by
      simp only [q, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
    have hxr : ‖x - p‖ < r := mem_ball_iff_norm.1 hx
    have b : ∀ j : Fin 3, |l j * (x - p) j| ≤ A * r := fun j => by
      rw [abs_mul]
      exact mul_le_mul (h.slope j) ((PiLp.norm_apply_le (x - p) j).trans hxr.le) (abs_nonneg _) hA
    rw [e, Fin.sum_univ_three]
    linarith [(abs_le.1 (b 0)).1, (abs_le.1 (b 1)).1, (abs_le.1 (b 2)).1]
  let φ' : R3 → ℝ := fun x => φ x * (q x)⁻¹
  have hts : tsupport φ' ⊆ tsupport φ := closure_mono (Function.support_mul_subset_left _ _)
  have hφ' : ContDiff ℝ ∞ φ' := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ tsupport φ
    · exact hφ.contDiffAt.mul (hq.contDiffAt.inv (hqx x (hs hx)).ne')
    · have hev : φ' =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp fun hx' => hx (hts hx')
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨φ', hφ', hts.trans hs, ?_⟩
  have hinv := h.inv_contDiff hm
  rw [h1MulSmooth_embH1 hL hinv (contDiff_one_of_top hφ)]
  refine h1_ext ?_
  filter_upwards [h1c_embH1_ae hL ((hinv.of_le (by norm_num)).mul (contDiff_one_of_top hφ)),
    h1c_embH1_ae hL (contDiff_one_of_top hφ'), ae_supNorm3_lt L] with x k1 k2 k3
  -- the two functions agree near every point of the open box
  have hloc : (fun x => (s x)⁻¹ * φ x) =ᶠ[𝓝 x] φ' := by
    by_cases hx : x ∈ tsupport φ
    · have hb : ball p r ∩ {y | supNorm3 y < L / 2} ∈ 𝓝 x :=
        (isOpen_ball.inter (isOpen_lt continuous_supNorm3 continuous_const)).mem_nhds ⟨hs hx, k3⟩
      filter_upwards [hb] with y hy
      have h1 := (supNorm3_mem_ball hy.1).1
      simp only [φ', q]
      rw [h.eq y (by linarith) hy.2.le, mul_comm]
    · have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
      filter_upwards [hev] with y hy
      simp only [φ', hy, mul_zero, zero_mul]
  refine ⟨?_, fun j => ?_⟩
  · rw [k1.1, k2.1]; exact hloc.self_of_nhds
  · rw [k1.2, k2.2]
    change fderiv ℝ (fun x => (s x)⁻¹ * φ x) x _ = fderiv ℝ φ' x _
    rw [hloc.fderiv_eq]

/-- Dividing by `s` is bounded on functions of the layer. -/
theorem norm_inv_mul_le {L σ m A : ℝ} (hm : 0 < m) {γ s : R3 → ℝ} {a : ℝ} {l : Fin 3 → ℝ}
    (h : AffineLayer L σ m A γ s a l) {f : H1Box3 L} (hf : LayerSupported σ f) :
    ‖h1MulSmooth L (h.inv_contDiff hm) f‖ ≤ 3 * (1 / m + A / m ^ 2) * ‖f‖ := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (h.slope 0)
  refine norm_le_of_coeff (by positivity) ?_
  filter_upwards [h1c_h1MulSmooth_ae L (h.inv_contDiff hm) f, hf, ae_supNorm3_lt L]
    with x k1 h3 h4
  rw [k1.1]
  simp only [k1.2]
  rcases lt_or_ge (supNorm3 x) σ with hx | hx
  · simp only [h3 hx]; simp
  have p1 := hm.trans_le (h.bnd x).1
  have q1 : |(s x)⁻¹| ≤ 1 / m := by
    rw [abs_of_pos (inv_pos.2 p1), one_div]; exact inv_anti₀ hm (h.bnd x).1
  have hAm : 0 ≤ A / m ^ 2 := by positivity
  refine ⟨?_, fun j => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (q1.trans (by linarith)) (abs_nonneg _)
  · rw [gradVec_inv h.contDiff (h.ne_zero hm), h.grad x hx h4]
    have q2 : |-l j / s x ^ 2| ≤ A / m ^ 2 := by
      rw [abs_div, abs_neg, abs_of_pos (pow_pos p1 2)]
      exact div_le_div₀ hA (h.slope j) (by positivity) (pow_le_pow_left₀ hm.le (h.bnd x).1 2)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have m1 := mul_le_mul_of_nonneg_right q1 (abs_nonneg (h1c f j.succ x))
    have m2 := mul_le_mul_of_nonneg_left q2 (abs_nonneg (h1c f 0 x))
    have m3 : 0 ≤ A / m ^ 2 * |h1c f j.succ x| := by positivity
    have m4 : 0 ≤ 1 / m * |h1c f 0 x| := by positivity
    linarith

/-- The flux of `s₁ u₁ - s₂ u₂ - (s₁ - s₂) g` through a small boundary ball is bounded by the data
on that ball. -/
theorem abs_flux_le {L σ m A c C η : ℝ} (hL : 0 < L) (hc : 0 < c)
    {γ₁ γ₂ s₁ s₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) {a₁ a₂ : ℝ}
    {l₁ l₂ : Fin 3 → ℝ} (hm : 0 < m) (hA : 0 ≤ A) (h₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁)
    (h₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂) (hη : 0 ≤ η) (hcl : LayersClose L σ η s₁ s₂ l₁ l₂)
    {p : R3} (hp : IsBoxBdryPoint L p) {s r : ℝ} (hs0 : 0 < s) (hsr : s ≤ r)
    (hsm : 6 * (A * s) ≤ m) (hsσ : s ≤ L / 2 - σ) {g : H1Box3 L} (hg : ‖g‖ ≤ 1)
    (hdata : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ), tsupport φ ⊆ ball p r →
        |dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ g (embH1 L hL φ (contDiff_one_of_top hφ))| ≤
          η * ‖embH1 L hL φ (contDiff_one_of_top hφ)‖) {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs' : tsupport φ ⊆ ball p s) :
    |h1AnisoBilin L (fun _ => 1) (mulDiff hL hc hγ₁ hγ₂ hb₁ hb₂ h₁.contDiff h₂.contDiff g -
        traceDiff h₁.contDiff h₂.contDiff g) (embH1 L hL φ (contDiff_one_of_top hφ))| ≤
      η * ((3 * (1 / m + A / m ^ 2) + fluxConst m A c C + 6) *
        Real.sqrt (16 * s ^ 4 + 4 * s ^ 2)) * Real.sqrt (∫ x, Δ φ x ^ 2) := by
  have hC : 0 < C := hc.trans_le ((hb₁ 0).1.trans (hb₁ 0).2)
  have hfc : 0 ≤ fluxConst m A c C := by unfold fluxConst; positivity
  set v := mulDiff hL hc hγ₁ hγ₂ hb₁ hb₂ h₁.contDiff h₂.contDiff g
  set d := traceDiff h₁.contDiff h₂.contDiff g
  set f := embH1 L hL φ (contDiff_one_of_top hφ)
  have hf : LayerSupported σ f := by
    filter_upwards [h1c_embH1_ae hL (contDiff_one_of_top hφ)] with x hx hxσ k
    have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp fun h => by
      have h1 := (supNorm3_mem_ball (hs' h)).1
      have h2 : L / 2 ≤ supNorm3 p := by
        obtain ⟨-, k, hk⟩ := hp; exact hk ▸ abs_le_supNorm3 p k
      linarith
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [hx.1]; exact hev.self_of_nhds
    · rw [hx.2]; exact gradVec_eq_zero_of_eventuallyEq hev j
  obtain ⟨φ', hφ', hsφ, hφe⟩ := exists_div_test hL hm (by linarith) h₁ hp hsm hsσ hφ hs'
  have k1 := flux_compare hL hc hγ₁ hγ₂ hb₁ hb₂ hm h₁ h₂ hη hA hcl g hf
  have k2 := hdata φ' hφ' (hsφ.trans (ball_subset_ball hsr))
  have k3 := norm_inv_mul_le hm h₁ hf
  have k4 := abs_bilin_traceDiff_le h₁ h₂ hη hcl g hf
  rw [hφe] at k1 k3
  have hgf : ‖g‖ * ‖f‖ ≤ ‖f‖ := mul_le_of_le_one_left (norm_nonneg _) hg
  have k5 : ‖f‖ ≤ _ := (boxNorm_eq_norm f).symm.le.trans (boxNorm_le_laplacian hL hφ hs0 hs')
  rw [← h1AnisoBilin_one_sub_left]
  have k6 : |h1AnisoBilin L (fun _ => 1) v f - h1AnisoBilin L (fun _ => 1) d f| ≤
      η * (3 * (1 / m + A / m ^ 2) * ‖f‖) + fluxConst m A c C * η * ‖f‖ + 6 * η * ‖f‖ := by
    have j1 := abs_le.1 k1
    have j2 := abs_le.1 (k2.trans (mul_le_mul_of_nonneg_left k3 hη))
    have j3 := abs_le.1 k4
    have j4 := mul_le_mul_of_nonneg_left hgf (mul_nonneg hfc hη)
    have j5 := mul_le_mul_of_nonneg_left hgf (by positivity : 0 ≤ 6 * η)
    rw [abs_le]; constructor <;> linarith [j1.1, j1.2, j2.1, j2.2, j3.1, j3.2]
  refine k6.trans ?_
  calc _ = η * (3 * (1 / m + A / m ^ 2) + fluxConst m A c C + 6) * ‖f‖ := by ring
    _ ≤ η * (3 * (1 / m + A / m ^ 2) + fluxConst m A c C + 6) *
        (Real.sqrt (16 * s ^ 4 + 4 * s ^ 2) * Real.sqrt (∫ x, Δ φ x ^ 2)) := by gcongr
    _ = _ := by ring

/-- Adding the small boundary values back, on a ball inside the box. -/
theorem ball_start {L η W : ℝ} {v d g : H1Box3 L} {z : R3} {ρ : ℝ}
    (hin : closedBall z ρ ⊆ boxSetND b3 L)
    (hd : ∀ᵐ x ∂(μBox3 L), x ∈ closedBall z ρ → |h1c d 0 x| ≤ η * |h1c g 0 x|) (hg : ‖g‖ ≤ 1)
    (hw : ∫ x in closedBall z ρ, (boxSetND b3 L).indicator (h1c (v - d) 0) x ^ 2 ≤ W) :
    ∫ x in closedBall z ρ, h1c v 0 x ^ 2 ≤ 2 * W + 2 * η ^ 2 := by
  set B := closedBall z ρ
  have hBm : (volume.restrict B) = (μBox3 L).restrict B :=
    (Measure.restrict_restrict_of_subset hin).symm
  have hI : ∀ u : H1Box3 L, IntegrableOn (fun x => h1c u 0 x ^ 2) B (μBox3 L) := fun u =>
    (integrable_sq_of_memLp (memLp_h1c L u 0)).integrableOn
  have hw1 : ∫ x in B, h1c (v - d) 0 x ^ 2 ∂(μBox3 L) ≤ W := by
    rw [← hBm]
    refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_) hw
    simp only [indicator_of_mem (hin hx)]
  have hd1 : ∫ x in B, h1c d 0 x ^ 2 ∂(μBox3 L) ≤ η ^ 2 := by
    calc _ ≤ ∫ x in B, η ^ 2 * h1c g 0 x ^ 2 ∂(μBox3 L) := by
          refine setIntegral_mono_on_ae (hI d) ((hI g).const_mul _) measurableSet_closedBall ?_
          filter_upwards [hd] with x h1 hx
          rw [← sq_abs, ← sq_abs (h1c g 0 x), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (h1 hx) 2
      _ ≤ η ^ 2 * 1 := by
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine (setIntegral_le_integral (integrable_sq_of_memLp (memLp_h1c L g 0))
            (ae_of_all _ fun x => sq_nonneg _)).trans ?_
          rw [← h1ValNormSq_eq_h1c]
          have : 0 ≤ h1GradNormSq L g := sq_nonneg _
          linarith [h1_norm_sq_eq L g, pow_le_one₀ (n := 2) (norm_nonneg _) hg]
      _ = _ := mul_one _
  rw [hBm]
  calc _ ≤ ∫ x in B, (2 * h1c (v - d) 0 x ^ 2 + 2 * h1c d 0 x ^ 2) ∂(μBox3 L) := by
        refine setIntegral_mono_on_ae (hI v) (((hI _).const_mul _).add ((hI _).const_mul _))
          measurableSet_closedBall ?_
        filter_upwards [h1c_sub_ae L v d] with x h3 _
        rw [h3]
        nlinarith [sq_nonneg (h1c v 0 x - 2 * h1c d 0 x)]
    _ ≤ _ := by
        rw [integral_add ((hI _).const_mul _) ((hI _).const_mul _), integral_const_mul,
          integral_const_mul]
        linarith

/-- **One pass: from one patch to the whole boundary.** Fix an input `g` with `‖g‖ ≤ 1`. If
`⟨(Λ_{γ₁} - Λ_{γ₂}) g, φ⟩` is at most `η ‖φ‖` for every test function `φ` of a small ball around
one boundary point `p`, and the two affine layers are `η`-close, then the same pairing is at most
`K η^τ ‖h‖` for every `h`, with `K` and `τ > 0` independent of `g` and of the conductivities. -/
theorem exists_pass {L σ m A c C : ℝ} (hL : 0 < L) (hc : 0 < c) (hcC : c ≤ C) (hm : 0 < m)
    (hA : 0 < A) (hσ0 : 0 < σ) (hσL : σ < L / 2) {p : R3} (hp : IsBoxBdryPoint L p) {r : ℝ}
    (hr : 0 < r) :
    ∃ K τ : ℝ, 0 ≤ K ∧ 0 < τ ∧ ∀ (γ₁ γ₂ s₁ s₂ : R3 → ℝ) (hγ₁ : Continuous γ₁)
      (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
      (a₁ a₂ : ℝ) (l₁ l₂ : Fin 3 → ℝ), AffineLayer L σ m A γ₁ s₁ a₁ l₁ →
      AffineLayer L σ m A γ₂ s₂ a₂ l₂ → ∀ (η : ℝ), 0 < η → η ≤ 1 →
      LayersClose L σ η s₁ s₂ l₁ l₂ → ∀ g : H1Box3 L, ‖g‖ ≤ 1 →
      (∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ), tsupport φ ⊆ ball p r →
        |dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ g (embH1 L hL φ (contDiff_one_of_top hφ))| ≤
          η * ‖embH1 L hL φ (contDiff_one_of_top hφ)‖) →
      ∀ (h : R3 → ℝ) (hh : ContDiff ℝ 2 h),
        |dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ g (embH1 L hL h (hh.of_le (by norm_num)))| ≤
          K * η ^ τ * ‖embH1 L hL h (hh.of_le (by norm_num))‖ := by
  have hC : 0 < C := hc.trans_le hcC
  set s := min (min r (m / (6 * A))) (L / 2 - σ) with hs
  have hs0 : 0 < s := lt_min (lt_min hr (by positivity)) (by linarith)
  have hsr : s ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hsσ : s ≤ L / 2 - σ := min_le_right _ _
  have hsm : 6 * (A * s) ≤ m := by
    have := (le_div_iff₀ (by positivity : 0 < 6 * A)).1
      ((min_le_left _ _).trans (min_le_right _ _) : s ≤ m / (6 * A))
    linarith
  set ρ := s / 160 with hρ
  have hρ0 : 0 < ρ := by positivity
  set t := s / (4 * L) with ht
  have htL : t * L = s / 4 := by rw [ht]; field_simp
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * L / ρ)
  have hN' : 2 * L ≤ N * ρ := ((div_lt_iff₀ hρ0).1 hN).le
  obtain ⟨hθ0, hθ1⟩ := chainExponent_mem
  set T₁ := chainExponent ^ 80 with hT₁
  set T := chainExponent ^ (4 * N) with hT
  have hT₁0 : 0 < T₁ := by positivity
  have hT0 : 0 < T := by positivity
  have hT₁1 : T₁ ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
  have hT1 : T ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
  have hfc : 0 ≤ fluxConst m A c C := by unfold fluxConst; positivity
  set E := (3 * (1 / m + A / m ^ 2) + fluxConst m A c C + 6) *
    Real.sqrt (16 * s ^ 4 + 4 * s ^ 2) with hE
  have hE0 : 0 ≤ E := by positivity
  set V := valConst L A c C with hV
  have hV0 : 0 ≤ V := by rw [hV]; unfold valConst; positivity
  -- the frame
  set σ' := σ + 10 * ρ with hσ'
  set b' := L / 2 - 10 * ρ with hb'
  have hsρ : s = 160 * ρ := by rw [hρ]; ring
  have hσb : σ' < b' := by rw [hσ', hb']; linarith
  have hbL : b' < L / 2 := by rw [hb']; linarith
  set b'' := (b' + L / 2) / 2 with hb''
  have hbb : b' < b'' := by rw [hb'']; linarith
  have hbL' : b'' ≤ L / 2 := by rw [hb'']; linarith
  -- the rate
  set δ : ℝ → ℝ := fun ε => 2 * (2 * ((2 * (ε * E) ^ 2) ^ T₁ *
    (2 * (2 * V) + 2 * E ^ 2) ^ (1 - T₁)) + 2 * (ε * E) ^ 2) + 2 * ε ^ 2 with hδ
  set F : ℝ → ℝ := fun ε => ((gridN b' ρ + 1) ^ 3 : ℕ) *
    ((δ ε ^ T * V ^ (1 - T)) ^ T * V ^ (1 - T)) with hF
  have mulr : ∀ {f : ℝ → ℝ} {k : ℝ}, 0 ≤ k → IsRate f → IsRate fun ε => f ε * k :=
    fun hk hf => by simpa only [mul_comm] using hf.const_mul hk
  have hid : IsRate fun ε => ε := ⟨1, 1, zero_le_one, one_pos, fun ε h0 _ => ⟨h0.le, by simp⟩⟩
  have hsq : IsRate fun ε => ε ^ 2 := by
    refine ⟨1, 2, zero_le_one, two_pos, fun ε h0 _ => ⟨by positivity, le_of_eq ?_⟩⟩
    rw [Real.rpow_two, one_mul]
  have hx : IsRate fun ε => 2 * (ε * E) ^ 2 := by
    simpa only [mul_pow] using (mulr (sq_nonneg E) hsq).const_mul two_pos.le
  have hδr : IsRate δ :=
    ((((mulr (by positivity) (hx.rpow hT₁0)).const_mul two_pos.le).add hx).const_mul
      two_pos.le).add (hsq.const_mul two_pos.le)
  have hFr : IsRate F := (mulr (by positivity) ((mulr (by positivity)
    (hδr.rpow hT0)).rpow hT0)).const_mul (Nat.cast_nonneg _)
  set S := psiSlope σ' b' with hS
  have hfin : IsRate fun ε => (3 * ((12 + 48 * S ^ 2) * ε ^ 2 + 48 * S ^ 2 * F ε) ^ (1 / 2 : ℝ) +
      fluxConst m A c C * ε) * (3 * (A * (1 + psiSlope b' b''))) :=
    mulr (by have := psiSlope_nonneg hbb; positivity)
      (((((hsq.const_mul (by positivity)).add (hFr.const_mul (by positivity))).rpow
        (by norm_num)).const_mul (by norm_num)).add (hid.const_mul hfc))
  obtain ⟨K, τ, hK, hτ, hrate⟩ := hfin
  refine ⟨K, τ, hK, hτ, fun γ₁ γ₂ s₁ s₂ hγ₁ hγ₂ hb₁ hb₂ a₁ a₂ l₁ l₂ h₁ h₂ η hη hη1 hcl g hg hdata
    h hh => ?_⟩
  set v := mulDiff hL hc hγ₁ hγ₂ hb₁ hb₂ h₁.contDiff h₂.contDiff g with hv
  set d := traceDiff h₁.contDiff h₂.contDiff g with hd
  have hw0 : v - d ∈ H10Box3 L hL :=
    mulDiff_sub_mem hL hc hγ₁ hγ₂ hb₁ hb₂ h₁.contDiff h₂.contDiff g
  have hg2 : ‖g‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hg
  obtain ⟨hvV, hwV⟩ := val_mulDiff_le hL hc hγ₁ hγ₂ hb₁ hb₂ h₁ h₂ hm g
  rw [← hV] at hvV hwV
  replace hvV : ‖h1ValLp L v‖ ^ 2 ≤ V := by
    change h1ValNormSq L v ≤ V
    rw [h1ValNormSq_eq_h1c]
    exact hvV.trans (mul_le_of_le_one_right hV0 hg2)
  replace hwV : ∫ x, h1c (v - d) 0 x ^ 2 ∂(μBox3 L) ≤ 2 * V :=
    hwV.trans (mul_le_of_le_one_right (by positivity) hg2)
  -- the data bound the flux through the patch
  have hflux := fun φ hφ hs' => abs_flux_le hL hc hγ₁ hγ₂ hb₁ hb₂ hm hA.le h₁ h₂ hη.le hcl hp hs0
    hsr hsm hsσ hg hdata (φ := φ) hφ hs'
  have hcross := crossing hL hp hs0 (fun φ hφ _ j => h10_ibp hL hφ j hw0)
    (mul_nonneg hη.le hE0) hflux hwV (t := t) (ρ := ρ) (N := 80) hρ0
    (by linarith) (by linarith) (by push_cast; linarith) (by norm_num)
  have ht1 : t < 1 := by rw [ht, div_lt_one (by positivity)]; linarith
  have hpσ' : supNorm3 p = L / 2 := by
    obtain ⟨hpb, k, hk⟩ := id hp
    obtain ⟨i, hi⟩ := exists_abs_eq_supNorm3 p
    exact le_antisymm (hi ▸ hpb i) (hk ▸ abs_le_supNorm3 p k)
  have hzs : supNorm3 ((1 - t) • p) = L / 2 - s / 8 := by
    rw [supNorm3_smul, abs_of_pos (by linarith), hpσ']; linarith
  have hin : closedBall ((1 - t) • p) ρ ⊆ boxSetND b3 L :=
    closedBall_subset_box (by rw [hzs]; linarith)
  set B := closedBall ((1 - t) • p) ρ with hB
  have hw1 : ∫ x in B, (boxSetND b3 L).indicator (h1c (v - d) 0) x ^ 2 ≤
      2 * ((2 * (η * E) ^ 2) ^ T₁ * (2 * (2 * V) + 2 * E ^ 2) ^ (1 - T₁)) + 2 * (η * E) ^ 2 := by
    refine hcross.trans ?_
    have : 2 * (2 * V) + 2 * (η * E) ^ 2 ≤ 2 * (2 * V) + 2 * E ^ 2 := by
      have : η * E ≤ E := mul_le_of_le_one_left hE0 hη1
      gcongr
    have h1T : 0 ≤ 1 - T₁ := by linarith
    gcongr
  have h0 : ∫ y in B, h1c v 0 y ^ 2 ≤ δ η :=
    ball_start hin ((traceDiff_layer h₁ h₂ hcl g).mono fun x h1 hx =>
      (h1 (by have h2 := le_supNorm3_of_mem_closedBall hx; rw [hzs] at h2; linarith)).1) hg hw1
  have hδ0 : 0 ≤ δ η := by simp only [hδ]; positivity
  have hframe := frame_small_of_layer hL hσ0 hρ0 (by linarith) (fun φ hφ hφb hφ0 =>
      mulDiff_harmonic hL hc hγ₁ hγ₂ hb₁ hb₂ hm h₁ h₂ g
        (embH1_mem_H10Box3 hL (contDiff_two_of_top hφ) hφb) (by
          filter_upwards [h1c_embH1_ae hL (contDiff_one_of_top hφ)] with x hx hxσ k
          refine Fin.cases ?_ (fun j => ?_) k
          · rw [hx.1]; exact (hφ0 x hxσ).1
          · rw [hx.2]; exact (hφ0 x hxσ).2 j)) hvV
    (z := (1 - t) • p) (by constructor <;> rw [hzs] <;> linarith) hδ0 h0 hN'
  have hΦ : ∫ x in frameSet σ' b', h1c v 0 x ^ 2 ∂(μBox3 L) ≤ F η := by
    rw [Measure.restrict_restrict_of_subset (frameSet_subset_box hbL)]
    exact hframe
  have hF0 : 0 ≤ F η := by simp only [hF]; positivity
  refine (abs_dtnGap_le_of_frame hL hc hγ₁ hγ₂ hb₁ hb₂ hm h₁ h₂ hη.le hA.le hcl
    (a := σ') (b := b') (b' := b'') (by linarith) (by linarith) hσb hbb hbL' g hΦ hh).trans ?_
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (hrate η hη hη1).2) (norm_nonneg _)
  beta_reduce
  rw [← Real.sqrt_eq_rpow]
  have hψ := psiSlope_nonneg hbb
  refine mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (add_le_add ?_ le_rfl)) (by norm_num)) ?_) (by positivity)
  · exact mul_le_of_le_one_right (by positivity) hg2
  · exact mul_le_of_le_one_right (by positivity) hg

/-! ## Two passes: from two patches to the whole boundary -/

section Gap

variable {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁)
  (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)

theorem dtnGap_symm (g h : H1Box3 L) :
    dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ g h = dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ h g := by
  unfold dtnGap
  rw [weakAnisoDtNPairing_symm, weakAnisoDtNPairing_symm hL hc (continuous_isoMat3 hγ₂)]

theorem dtnGap_smul_right (g h : H1Box3 L) (t : ℝ) :
    dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ g (t • h) = t * dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ g h := by
  unfold dtnGap weakAnisoDtNPairing
  rw [h1AnisoBilin_smul_right hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁),
    h1AnisoBilin_smul_right hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)]
  ring

theorem dtnGap_smul_left (g h : H1Box3 L) (t : ℝ) :
    dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ (t • g) h = t * dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ g h := by
  rw [dtnGap_symm, dtnGap_smul_right, dtnGap_symm]

theorem abs_dtnGap_le (g h : H1Box3 L) :
    |dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ g h| ≤ 2 * (C * (C / c)) * (‖g‖ * ‖h‖) := by
  have h1 := abs_pairing_le hL hc hγ₁ hb₁ g h
  have h2 := abs_pairing_le hL hc hγ₂ hb₂ g h
  exact (abs_sub _ _).trans (by linarith)

/-- A bound for inputs of norm at most one extends to all inputs by homogeneity. -/
theorem dtnGap_scale {B : ℝ} {g h : H1Box3 L} (hB : ‖‖g‖⁻¹ • g‖ ≤ 1 →
    |dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ (‖g‖⁻¹ • g) h| ≤ B * ‖h‖) :
    |dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ g h| ≤ B * (‖g‖ * ‖h‖) := by
  rcases (norm_nonneg g).eq_or_lt with h0 | h0
  · have h1 := abs_dtnGap_le hL hc hγ₁ hγ₂ hb₁ hb₂ g h
    rw [← h0, zero_mul, mul_zero] at h1 ⊢
    exact h1
  · have h1 := hB (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'])
    rw [dtnGap_smul_left, abs_mul, abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0] at h1
    linarith

end Gap

/-- **From two small patches to the whole boundary, across affine layers.** Let `√γ₁` and `√γ₂`
be affine, with unknown coefficients, in the layer `{σ ≤ ‖x‖_∞ ≤ L/2}` of the box. If the data
agree up to `η` for inputs in a small ball around `q` and outputs in a small ball around `p`
(two boundary points, equal or not) and the two layers are `η`-close, then for **all** boundary
data `g`, `h` the pairings differ by at most `K η^τ ‖g‖ ‖h‖`. -/
theorem full_data_of_patches {L σ m A c C : ℝ} (hL : 0 < L) (hc : 0 < c) (hcC : c ≤ C)
    (hm : 0 < m) (hA : 0 < A) (hσ0 : 0 < σ) (hσL : σ < L / 2) {V_D V_N : Set R3}
    (hVD : IsOpen V_D) (hVN : IsOpen V_N) (hD : ∃ q ∈ V_D, IsBoxBdryPoint L q)
    (hN : ∃ p ∈ V_N, IsBoxBdryPoint L p) :
    ∃ K τ : ℝ, 0 ≤ K ∧ 0 < τ ∧ ∀ (γ₁ γ₂ s₁ s₂ : R3 → ℝ) (hγ₁ : Continuous γ₁)
      (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
      (a₁ a₂ : ℝ) (l₁ l₂ : Fin 3 → ℝ), AffineLayer L σ m A γ₁ s₁ a₁ l₁ →
      AffineLayer L σ m A γ₂ s₂ a₂ l₂ → ∀ (η : ℝ), 0 < η → η ≤ 1 →
      LayersClose L σ η s₁ s₂ l₁ l₂ →
      LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N η →
      ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
        |dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ (embH1 L hL g (hg.of_le (by norm_num)))
            (embH1 L hL h (hh.of_le (by norm_num)))| ≤
          K * η ^ τ * (‖embH1 L hL g (hg.of_le (by norm_num))‖ *
            ‖embH1 L hL h (hh.of_le (by norm_num))‖) := by
  have hC : 0 < C := hc.trans_le hcC
  obtain ⟨q, hqD, hq⟩ := hD
  obtain ⟨p, hpN, hp⟩ := hN
  obtain ⟨r₁, hr₁, hB₁⟩ := Metric.isOpen_iff.1 hVD q hqD
  obtain ⟨r₂, hr₂, hB₂⟩ := Metric.isOpen_iff.1 hVN p hpN
  obtain ⟨K₁, τ₁, hK₁, hτ₁, H₁⟩ := exists_pass hL hc hcC hm hA hσ0 hσL hp hr₂
  obtain ⟨K₂, τ₂, hK₂, hτ₂, H₂⟩ := exists_pass hL hc hcC hm hA hσ0 hσL hq hr₁
  set τ := min τ₁ 1 with hτ
  have hτ0 : 0 < τ := lt_min hτ₁ one_pos
  set Q := 2 * (C * (C / c)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨(K₂ + Q) * (K₁ + 1) ^ τ₂, τ * τ₂, by positivity, by positivity,
    fun γ₁ γ₂ s₁ s₂ hγ₁ hγ₂ hb₁ hb₂ a₁ a₂ l₁ l₂ h₁ h₂ η hη hη1 hcl hdata g h hg hh => ?_⟩
  -- first pass: inputs of the first patch, all outputs
  have pass₁ : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ), tsupport φ ⊆ ball q r₁ →
      ∀ (h : R3 → ℝ) (hh : ContDiff ℝ 2 h),
      |dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ (embH1 L hL φ (contDiff_one_of_top hφ))
        (embH1 L hL h (hh.of_le (by norm_num)))| ≤ K₁ * η ^ τ₁ *
          (‖embH1 L hL φ (contDiff_one_of_top hφ)‖ * ‖embH1 L hL h (hh.of_le (by norm_num))‖) :=
    fun φ hφ hsφ h hh => dtnGap_scale hL hc hγ₁ hγ₂ hb₁ hb₂ fun hn =>
      H₁ γ₁ γ₂ s₁ s₂ hγ₁ hγ₂ hb₁ hb₂ a₁ a₂ l₁ l₂ h₁ h₂ η hη hη1 hcl _ hn
        (fun ψ hψ hsψ => by
          set e := embH1 L hL φ (contDiff_one_of_top hφ)
          have h1 := hdata φ ψ hφ hψ (vanishesOffPatch_of_tsupport (hsφ.trans hB₁))
            (vanishesOffPatch_of_tsupport (hsψ.trans hB₂))
          rw [boxNorm_eq_norm, boxNorm_eq_norm] at h1
          rw [dtnGap_smul_left, abs_mul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
          calc _ ≤ ‖e‖⁻¹ * (η * ‖e‖ * ‖embH1 L hL ψ (contDiff_one_of_top hψ)‖) :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (norm_nonneg _))
            _ = (‖e‖⁻¹ * ‖e‖) * (η * ‖embH1 L hL ψ (contDiff_one_of_top hψ)‖) := by ring
            _ ≤ 1 * (η * ‖embH1 L hL ψ (contDiff_one_of_top hψ)‖) :=
                mul_le_mul_of_nonneg_right inv_mul_le_one (by positivity)
            _ = _ := one_mul _) h hh
  set G := embH1 L hL g (hg.of_le (by norm_num))
  set H := embH1 L hL h (hh.of_le (by norm_num))
  set ξ := (K₁ + 1) * η ^ τ with hξ
  have hξ0 : 0 < ξ := by positivity
  have hητ : η ≤ η ^ τ := by
    calc η = η ^ (1 : ℝ) := (Real.rpow_one η).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hη hη1 (min_le_right _ _)
  have hηξ : η ≤ ξ := hητ.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have hKξ : K₁ * η ^ τ₁ ≤ ξ := by
    refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_ge hη hη1 (min_le_left _ _)
  have hpow : ξ ^ τ₂ = (K₁ + 1) ^ τ₂ * η ^ (τ * τ₂) := by
    rw [hξ, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hη.le]
  have hgoal : (K₂ + Q) * (K₁ + 1) ^ τ₂ * η ^ (τ * τ₂) = (K₂ + Q) * ξ ^ τ₂ := by
    rw [hpow]; ring
  rw [hgoal]
  rcases le_or_gt ξ 1 with hξ1 | hξ1
  · -- second pass: the roles of input and output are exchanged
    refine (dtnGap_scale hL hc hγ₁ hγ₂ hb₁ hb₂ (B := K₂ * ξ ^ τ₂) fun hn =>
      H₂ γ₁ γ₂ s₁ s₂ hγ₁ hγ₂ hb₁ hb₂ a₁ a₂ l₁ l₂ h₁ h₂ ξ hξ0 hξ1
        ⟨fun x h1 h2 => (hcl.1 x h1 h2).trans hηξ, fun j => (hcl.2 j).trans hηξ⟩ _ hn
        (fun φ hφ hsφ => ?_) h hh).trans ?_
    · have h1 := pass₁ φ hφ hsφ g hg
      rw [dtnGap_smul_left, dtnGap_symm, abs_mul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
      calc _ ≤ ‖G‖⁻¹ * (K₁ * η ^ τ₁ * (‖embH1 L hL φ (contDiff_one_of_top hφ)‖ * ‖G‖)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (norm_nonneg _))
        _ = (‖G‖⁻¹ * ‖G‖) * (K₁ * η ^ τ₁ * ‖embH1 L hL φ (contDiff_one_of_top hφ)‖) := by ring
        _ ≤ 1 * (ξ * ‖embH1 L hL φ (contDiff_one_of_top hφ)‖) :=
            mul_le_mul inv_mul_le_one (mul_le_mul_of_nonneg_right hKξ (norm_nonneg _))
              (by positivity) zero_le_one
        _ = _ := one_mul _
    · have : 0 ≤ ξ ^ τ₂ := by positivity
      gcongr
      linarith
  · refine (abs_dtnGap_le hL hc hγ₁ hγ₂ hb₁ hb₂ G H).trans ?_
    have h1 : 1 ≤ ξ ^ τ₂ := Real.one_le_rpow hξ1.le hτ₂.le
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc Q ≤ K₂ + Q := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h1

/-! ## Overlapping patches: the affine layer is unknown -/

/-- **The class of conductivities.** `γ` is `C²` with values in `[c, C]`, its gradient is bounded
by `Λ` and `β`-Hölder on the closed box with constant `M`, and in the box off `B̄(0, R)` its square
root is an affine function. The affine function is not given and may differ between two members. -/
structure AffineLayerClass (L R c C Λ M β : ℝ) (γ : R3 → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 γ
  bnd : ∀ x, c ≤ γ x ∧ γ x ≤ C
  grad : HolderGradient L Λ M β γ
  layer : ∃ (a : ℝ) (l : Fin 3 → ℝ), ∀ x ∈ closedBox L, R < ‖x‖ → √(γ x) = a + ∑ j, l j * x j

section Class

variable {L R c C Λ M β : ℝ}

theorem supNorm3_of_bdry {p : R3} (hp : IsBoxBdryPoint L p) : supNorm3 p = L / 2 := by
  obtain ⟨hpb, k, hk⟩ := hp
  obtain ⟨i, hi⟩ := exists_abs_eq_supNorm3 p
  exact le_antisymm (hi ▸ hpb i) (hk ▸ abs_le_supNorm3 p k)

theorem mem_closedBox_iff {x : R3} : x ∈ closedBox L ↔ supNorm3 x ≤ L / 2 := by
  refine ⟨fun h => ?_, fun h j => (abs_le_supNorm3 x j).trans h⟩
  obtain ⟨i, hi⟩ := exists_abs_eq_supNorm3 x
  exact hi ▸ h i

theorem AffineLayerClass.contDiff_sqrt (hc : 0 < c) {γ : R3 → ℝ}
    (h : AffineLayerClass L R c C Λ M β γ) : ContDiff ℝ 2 fun x => √(γ x) :=
  h.contDiff.sqrt fun x => (hc.trans_le (h.bnd x).1).ne'

/-- The bound `A` for `√γ` and for its slopes in the layer. -/
def slopeConst (L C : ℝ) : ℝ := √C * (1 + 1 / L)

/-- A conductivity of the class has an affine layer in the sense of `AffineLayer`. -/
theorem AffineLayerClass.exists_affineLayer (hL : 0 < L) (hc : 0 < c) {σ : ℝ} (hσR : R < σ)
    (hσL : σ < L / 2) {γ : R3 → ℝ} (h : AffineLayerClass L R c C Λ M β γ) :
    ∃ (a : ℝ) (l : Fin 3 → ℝ),
      AffineLayer L σ (√c) (slopeConst L C) γ (fun x => √(γ x)) a l := by
  obtain ⟨a, l, hl⟩ := h.layer
  have hpos : ∀ x, 0 < γ x := fun x => hc.trans_le (h.bnd x).1
  have heq : ∀ x, σ ≤ supNorm3 x → supNorm3 x ≤ L / 2 → √(γ x) = a + ∑ j, l j * x j :=
    fun x h1 h2 => hl x (mem_closedBox_iff.2 h2) (hσR.trans_le (h1.trans (supNorm3_le_norm x)))
  have hCs : 0 ≤ √C := Real.sqrt_nonneg C
  have hA : √C ≤ slopeConst L C := le_mul_of_one_le_right hCs (by
    have : 0 ≤ 1 / L := by positivity
    linarith)
  refine ⟨a, l, h.contDiff_sqrt hc, fun x => (Real.sq_sqrt (hpos x).le).symm,
    fun x => ⟨Real.sqrt_le_sqrt (h.bnd x).1, (Real.sqrt_le_sqrt (h.bnd x).2).trans hA⟩, heq,
    fun x h1 h2 j => ?_, fun j => ?_⟩
  · have hO : {z : R3 | R < supNorm3 z ∧ supNorm3 z < L / 2} ∈ 𝓝 x :=
      ((isOpen_lt continuous_const continuous_supNorm3).inter
        (isOpen_lt continuous_supNorm3 continuous_const)).mem_nhds ⟨hσR.trans_le h1, h2⟩
    have e : (fun x => √(γ x)) =ᶠ[𝓝 x] fun z => a + ∑ i, l i * z i := by
      filter_upwards [hO] with z hz
      exact hl z (mem_closedBox_iff.2 hz.2.le) (hz.1.trans_le (supNorm3_le_norm z))
    let π : Fin 3 → (R3 →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
    have hd : HasFDerivAt (fun z : R3 => a + ∑ i, l i * z i) (∑ i, l i • π i) x := by
      refine (HasFDerivAt.fun_sum fun i _ => ?_).const_add a
      exact (π i).hasFDerivAt.const_mul (l i)
    change fderiv ℝ (fun x => √(γ x)) x (EuclideanSpace.single j 1) = l j
    rw [e.fderiv_eq, hd.fderiv]
    simp [π]
  · -- compare the two opposite points `±(L/2) e_j`
    have hy : ∀ t : ℝ, |t| = L / 2 → √(γ (t • EuclideanSpace.single j (1 : ℝ))) = a + l j * t :=
      fun t ht => by
      have hm : supNorm3 (t • EuclideanSpace.single j (1 : ℝ)) = L / 2 := by
        rw [supNorm3_smul, ht]
        have : supNorm3 (EuclideanSpace.single j (1 : ℝ)) = 1 := by
          fin_cases j <;> simp [supNorm3]
        rw [this, mul_one]
      rw [heq _ (by rw [hm]; exact hσL.le) hm.le]
      simp
    have h1 := hy (L / 2) (abs_of_pos (by positivity))
    have h2 := hy (-(L / 2)) (by rw [abs_neg, abs_of_pos (by positivity)])
    have b : ∀ x, 0 ≤ √(γ x) ∧ √(γ x) ≤ √C := fun x =>
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (h.bnd x).2⟩
    have b1 := b ((L / 2) • EuclideanSpace.single j (1 : ℝ))
    have b2 := b ((-(L / 2)) • EuclideanSpace.single j (1 : ℝ))
    rw [h1] at b1
    rw [h2] at b2
    have h3 : |l j| * L ≤ √C := by
      have : |l j * L| ≤ √C := by
        rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
      rwa [abs_mul, abs_of_pos hL] at this
    refine ((le_div_iff₀ hL).2 h3).trans ?_
    unfold slopeConst
    rw [mul_add, mul_one, mul_one_div]
    linarith

/-- In the layer, value and slope of `√γ` are those at a boundary point. -/
theorem slope_eq_at_bdry (hL : 0 < L) (hc : 0 < c) {σ m A : ℝ} (hσL : σ < L / 2) {γ : R3 → ℝ}
    (h : AffineLayerClass L R c C Λ M β γ) {a : ℝ} {l : Fin 3 → ℝ}
    (hl : AffineLayer L σ m A γ (fun x => √(γ x)) a l) {p : R3} (hp : IsBoxBdryPoint L p)
    (j : Fin 3) :
    l j = fderiv ℝ γ p (EuclideanSpace.single j 1) / (2 * √(γ p)) := by
  have hpos : 0 < γ p := hc.trans_le (h.bnd p).1
  have hcont : Continuous fun t : ℝ => gradVec (fun x => √(γ x)) ((1 - t) • p) j :=
    (continuous_gradVec_coord_h1 ((h.contDiff_sqrt hc).of_le (by norm_num)) j).comp (by fun_prop)
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [sub_zero, one_smul] at hlim
  have hpσ := supNorm3_of_bdry hp
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, l j = gradVec (fun x => √(γ x)) ((1 - t) • p) j := by
    have h1 : (0 : ℝ) < 1 - 2 * σ / L := by
      rw [sub_pos, div_lt_one hL]; linarith
    filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos h1)] with t ht
    have t1 := ht.2.trans_le (min_le_left _ _)
    have t2 := ht.2.trans_le (min_le_right _ _)
    have e : supNorm3 ((1 - t) • p) = (1 - t) * (L / 2) := by
      rw [supNorm3_smul, abs_of_pos (by linarith), hpσ]
    refine (hl.grad _ ?_ ?_ j).symm
    · rw [e]
      have : 2 * σ / L < 1 - t := by linarith
      rw [div_lt_iff₀ hL] at this
      linarith
    · rw [e]; nlinarith [ht.1]
  have h2 : l j = gradVec (fun x => √(γ x)) p j :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlim
  have h3 : HasFDerivAt (fun x => √(γ x)) ((1 / (2 * √(γ p))) • fderiv ℝ γ p) p :=
    (h.contDiff.differentiable (by norm_num) p).hasFDerivAt.sqrt hpos.ne'
  rw [h2]
  change fderiv ℝ (fun x => √(γ x)) p (EuclideanSpace.single j 1) = _
  rw [h3.fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- **The unknown affine layer from overlapping patches.** The two layers differ by at most
`K ε^{β/(1+β)}`, value and slopes, when the patches share one boundary point. -/
theorem layersClose_of_overlap (hL : 0 < L) (hc : 0 < c) (hcC : c ≤ C) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    (hβ : 0 < β) (hβ1 : β ≤ 1) {σ : ℝ} (hσL : σ < L / 2) {V_D V_N : Set R3}
    (hVD : IsOpen V_D) (hVN : IsOpen V_N) {p : R3} (hpD : p ∈ V_D) (hpN : p ∈ V_N)
    (hp : IsBoxBdryPoint L p) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (γ₁ γ₂ : R3 → ℝ) (h₁ : AffineLayerClass L R c C Λ M β γ₁)
      (h₂ : AffineLayerClass L R c C Λ M β γ₂) (m A a₁ a₂ : ℝ) (l₁ l₂ : Fin 3 → ℝ),
      AffineLayer L σ m A γ₁ (fun x => √(γ₁ x)) a₁ l₁ →
      AffineLayer L σ m A γ₂ (fun x => √(γ₂ x)) a₂ l₂ → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      LocalDtNClose hL hc (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N ε →
      LayersClose L σ (K * ε ^ (β / (1 + β))) (fun x => √(γ₁ x)) (fun x => √(γ₂ x)) l₁ l₂ := by
  obtain ⟨K₀, hK₀, H⟩ := boundary_gradient_sub_le (Λ := Λ) hL hc hcC hM hβ hβ1 hVD hVN hpD hpN hp
  set m := √c with hm_def
  have hm : 0 < m := Real.sqrt_pos.2 hc
  set D := K₀ / m + Λ / m ^ 3 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨1 + D + 1 / m + 3 * L * D, by
    have : 0 ≤ 1 / m := by positivity
    have : 0 ≤ 3 * L * D := by positivity
    linarith, fun γ₁ γ₂ h₁ h₂ m' A a₁ a₂ l₁ l₂ hl₁ hl₂ ε hε hε1 hdata => ?_⟩
  have hgrad := H γ₁ γ₂ h₁.contDiff.continuous h₂.contDiff.continuous h₁.bnd h₂.bnd ε h₁.grad
    h₂.grad hε hε1 hdata
  have hval := boundary_value_abs_sub_le hL hc h₁.contDiff.continuous h₂.contDiff.continuous
    h₁.bnd h₂.bnd hVD hVN hε.le hdata hpD hpN hp
  set θ := β / (1 + β) with hθ_def
  have hεθ : ε ≤ ε ^ θ := by
    calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hε hε1
        ((div_le_one (by linarith)).2 (by linarith))
  have hθ0 : 0 < ε ^ θ := by positivity
  have e1 := Real.mul_self_sqrt (hc.le.trans (h₁.bnd p).1)
  have e2 := Real.mul_self_sqrt (hc.le.trans (h₂.bnd p).1)
  have hq₁ := slope_eq_at_bdry hL hc hσL h₁ hl₁ hp
  have hq₂ := slope_eq_at_bdry hL hc hσL h₂ hl₂ hp
  have hpσ := supNorm3_of_bdry hp
  have hv₁ := hl₁.eq p (by linarith) hpσ.le
  have hv₂ := hl₂.eq p (by linarith) hpσ.le
  set s₁ := √(γ₁ p)
  set s₂ := √(γ₂ p)
  have hs₁ : m ≤ s₁ := Real.sqrt_le_sqrt (h₁.bnd p).1
  have hs₂ : m ≤ s₂ := Real.sqrt_le_sqrt (h₂.bnd p).1
  have hs₁0 : 0 < s₁ := hm.trans_le hs₁
  have hs₂0 : 0 < s₂ := hm.trans_le hs₂
  have d1 : |s₁ - s₂| ≤ ε ^ θ / m := by
    rw [le_div_iff₀ hm]
    refine le_trans ?_ (hval.trans hεθ)
    rw [show γ₁ p - γ₂ p = (s₁ - s₂) * (s₁ + s₂) by linear_combination e2 - e1, abs_mul,
      abs_of_pos (a := s₁ + s₂) (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hsl : ∀ j, |l₁ j - l₂ j| ≤ D * ε ^ θ := fun j => by
    set u : R3 := EuclideanSpace.single j 1
    have hu : ‖u‖ = 1 := by simp [u]
    have k1 : |fderiv ℝ γ₁ p u - fderiv ℝ γ₂ p u| ≤ K₀ * ε ^ θ := by
      have := (fderiv ℝ γ₁ p - fderiv ℝ γ₂ p).le_opNorm u
      rw [hu, mul_one] at this
      exact this.trans hgrad
    have k2 : |fderiv ℝ γ₂ p u| ≤ Λ := by
      have := (fderiv ℝ γ₂ p).le_opNorm u
      rw [hu, mul_one] at this
      exact this.trans (h₂.grad.grad p hp.1)
    rw [hq₁, hq₂, show fderiv ℝ γ₁ p u / (2 * s₁) - fderiv ℝ γ₂ p u / (2 * s₂) =
      (fderiv ℝ γ₁ p u - fderiv ℝ γ₂ p u) / (2 * s₁) +
        (s₂ - s₁) * fderiv ℝ γ₂ p u / (2 * s₁ * s₂) by field_simp; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos (a := 2 * s₁) (by positivity),
      abs_of_pos (a := 2 * s₁ * s₂) (by positivity), abs_mul, abs_sub_comm s₂]
    calc _ ≤ K₀ * ε ^ θ / m + ε ^ θ / m * Λ / m ^ 2 := by
          refine add_le_add (div_le_div₀ (by positivity) k1 hm (by linarith))
            (div_le_div₀ (by positivity) (mul_le_mul d1 k2 (abs_nonneg _) (by positivity))
              (by positivity) ?_)
          nlinarith [mul_le_mul hs₁ hs₂ hm.le hs₁0.le]
      _ = _ := by rw [hD]; field_simp
  have hKs : D * ε ^ θ ≤ (1 + D + 1 / m + 3 * L * D) * ε ^ θ := by
    have : 0 ≤ 1 / m := by positivity
    have : 0 ≤ 3 * L * D := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) hθ0.le
  refine ⟨fun x hx hxL => ?_, fun j => (hsl j).trans hKs⟩
  have w₁ := hl₁.eq x hx hxL.le
  have w₂ := hl₂.eq x hx hxL.le
  have e : √(γ₁ x) - √(γ₂ x) = (s₁ - s₂) + ∑ j, (l₁ j - l₂ j) * (x j - p j) := by
    rw [w₁, w₂, hv₁, hv₂]
    simp only [Fin.sum_univ_three]; ring
  have b : ∀ j, |(l₁ j - l₂ j) * (x j - p j)| ≤ D * ε ^ θ * L := fun j => by
    rw [abs_mul]
    refine mul_le_mul (hsl j) ?_ (abs_nonneg _) (by positivity)
    have h1 := abs_le.1 ((abs_le_supNorm3 x j).trans hxL.le)
    have h2 := abs_le.1 (hp.1 j)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add d1 (Finset.abs_sum_le_sum_abs _ _)).trans ?_)
  rw [Fin.sum_univ_three]
  have h4 : 0 ≤ (1 + D) * ε ^ θ := by positivity
  calc _ ≤ ε ^ θ / m + 3 * (D * ε ^ θ * L) := by linarith [b 0, b 1, b 2]
    _ ≤ (1 + D) * ε ^ θ + (ε ^ θ / m + 3 * (D * ε ^ θ * L)) := by linarith
    _ = _ := by ring

/-- **All boundary data from two overlapping patches, across an unknown affine layer.** Let `√γ₁`
and `√γ₂` be affine in the box off `B̄(0, R)`, `2R < L`, with unknown and possibly different
coefficients. If the data on two open sets `V_D` (inputs) and `V_N` (outputs) that share a
boundary point of the box agree up to `ε`, then the full Dirichlet-to-Neumann pairings differ by
at most `K ε^τ ‖g‖ ‖h‖` for all boundary data. `K` and `τ > 0` depend only on the patches and on
the class. -/
theorem full_data_of_overlapping_patches (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c) (hcC : c ≤ C)
    (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 < β) (hβ1 : β ≤ 1) {V_D V_N : Set R3} (hVD : IsOpen V_D)
    (hVN : IsOpen V_N) {p : R3} (hpD : p ∈ V_D) (hpN : p ∈ V_N) (hp : IsBoxBdryPoint L p) :
    ∃ K τ : ℝ, 0 ≤ K ∧ 0 < τ ∧ ∀ (γ₁ γ₂ : R3 → ℝ) (h₁ : AffineLayerClass L R c C Λ M β γ₁)
      (h₂ : AffineLayerClass L R c C Λ M β γ₂) (ε : ℝ), 0 < ε → ε ≤ 1 →
      LocalDtNClose hL hc (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N ε →
      ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
        |dtnGap hL hc h₁.contDiff.continuous h₂.contDiff.continuous h₁.bnd h₂.bnd
            (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))| ≤
          K * ε ^ τ * (‖embH1 L hL g (hg.of_le (by norm_num))‖ *
            ‖embH1 L hL h (hh.of_le (by norm_num))‖) := by
  have hC : 0 < C := hc.trans_le hcC
  obtain ⟨σ, hσ, hσL⟩ := exists_between (max_lt (by linarith : R < L / 2) (by positivity :
    (0 : ℝ) < L / 2))
  have hσR : R < σ := (le_max_left _ _).trans_lt hσ
  have hσ0 : 0 < σ := (le_max_right _ _).trans_lt hσ
  have hA : 0 < slopeConst L C := by
    unfold slopeConst; have := Real.sqrt_pos.2 hC; positivity
  obtain ⟨K₁, hK₁, H₁⟩ := layersClose_of_overlap (R := R) (Λ := Λ) hL hc hcC hΛ hM hβ hβ1 hσL
    hVD hVN hpD hpN hp
  obtain ⟨K₂, τ₂, hK₂, hτ₂, H₂⟩ := full_data_of_patches hL hc hcC (Real.sqrt_pos.2 hc) hA hσ0 hσL
    hVD hVN ⟨p, hpD, hp⟩ ⟨p, hpN, hp⟩
  set Q := 2 * (C * (C / c)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hK₁0 : 0 < K₁ := one_pos.trans_le hK₁
  refine ⟨(K₂ + Q) * K₁ ^ τ₂, β / (1 + β) * τ₂, by positivity, by positivity,
    fun γ₁ γ₂ h₁ h₂ ε hε hε1 hdata g h hg hh => ?_⟩
  obtain ⟨a₁, l₁, hl₁⟩ := h₁.exists_affineLayer hL hc hσR hσL
  obtain ⟨a₂, l₂, hl₂⟩ := h₂.exists_affineLayer hL hc hσR hσL
  have hcl := H₁ γ₁ γ₂ h₁ h₂ _ _ a₁ a₂ l₁ l₂ hl₁ hl₂ ε hε hε1 hdata
  set θ := β / (1 + β) with hθ_def
  set G := embH1 L hL g (hg.of_le (by norm_num))
  set H := embH1 L hL h (hh.of_le (by norm_num))
  set η := K₁ * ε ^ θ with hη
  have hη0 : 0 < η := by positivity
  have hεη : ε ≤ η := by
    calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ ε ^ θ := Real.rpow_le_rpow_of_exponent_ge hε hε1
        ((div_le_one (by linarith)).2 (by linarith))
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hK₁
  have hgoal : (K₂ + Q) * K₁ ^ τ₂ * ε ^ (θ * τ₂) = (K₂ + Q) * η ^ τ₂ := by
    rw [hη, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hε.le]; ring
  rw [hgoal]
  rcases le_or_gt η 1 with hη1 | hη1
  · refine (H₂ γ₁ γ₂ _ _ h₁.contDiff.continuous h₂.contDiff.continuous h₁.bnd h₂.bnd a₁ a₂ l₁ l₂
      hl₁ hl₂ η hη0 hη1 hcl (localDtNClose_le hdata hεη) g h hg hh).trans ?_
    have : 0 ≤ η ^ τ₂ := by positivity
    gcongr
    linarith
  · refine (abs_dtnGap_le hL hc _ _ h₁.bnd h₂.bnd G H).trans ?_
    have h1 : 1 ≤ η ^ τ₂ := Real.one_le_rpow hη1.le hτ₂.le
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc Q ≤ K₂ + Q := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h1

/-- Exact data: if the two maps agree on overlapping patches, they agree on the whole boundary. -/
theorem full_data_eq_of_overlapping_patches (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c)
    (hcC : c ≤ C) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 < β) (hβ1 : β ≤ 1) {V_D V_N : Set R3}
    (hVD : IsOpen V_D) (hVN : IsOpen V_N) {p : R3} (hpD : p ∈ V_D) (hpN : p ∈ V_N)
    (hp : IsBoxBdryPoint L p) {γ₁ γ₂ : R3 → ℝ} (h₁ : AffineLayerClass L R c C Λ M β γ₁)
    (h₂ : AffineLayerClass L R c C Λ M β γ₂)
    (hdata : LocalDtNClose hL hc (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N 0) (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 2 h) :
    dtnGap hL hc h₁.contDiff.continuous h₂.contDiff.continuous h₁.bnd h₂.bnd
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num))) = 0 := by
  obtain ⟨K, τ, hK, hτ, H⟩ := full_data_of_overlapping_patches hL hRL hc hcC hΛ hM hβ hβ1 hVD hVN
    hpD hpN hp
  set N := ‖embH1 L hL g (hg.of_le (by norm_num))‖ * ‖embH1 L hL h (hh.of_le (by norm_num))‖
  have hlim : Tendsto (fun ε : ℝ => K * ε ^ τ * N) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => ε ^ τ) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 τ (Or.inr hτ.le)).tendsto
      rw [Real.zero_rpow hτ.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using (h1.const_mul K).mul_const N
  refine abs_nonpos_iff.1 (ge_of_tendsto hlim ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  exact H γ₁ γ₂ h₁ h₂ ε hε.1 hε.2.le (localDtNClose_le hdata hε.1.le) g h hg hh

/-- The class contains a conductivity that is not constant in the layer: `√γ = 4L + x₀` in the
whole closed box. -/
theorem affineLayerClass_witness (hL : 0 < L) : ∃ γ : R3 → ℝ,
    AffineLayerClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 γ ∧
      ∀ x ∈ closedBox L, √(γ x) = 4 * L + x 0 := by
  obtain ⟨γ, hγc, hγb, hγH, hbox, hγ⟩ := affine_layer_witness hL
  let χ : ContDiffBump (0 : R3) := ⟨2 * L, 3 * L, by linarith, by linarith⟩
  let π : R3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let u : R3 → ℝ := fun x => 4 * L + χ x * π x
  have hu : ContDiff ℝ 2 u := contDiff_const.add (χ.contDiff.mul π.contDiff)
  have hb : ∀ x, |χ x * π x| ≤ 3 * L := fun x => by
    rcases lt_or_ge ‖x‖ (3 * L) with h | h
    · rw [abs_mul, abs_of_nonneg χ.nonneg]
      refine (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans ?_
      exact (PiLp.norm_apply_le x 0).trans h.le
    · have : χ x = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact h)
      rw [this, zero_mul, abs_zero]; linarith
  have hub : ∀ x, L ≤ u x ∧ u x ≤ 7 * L := fun x => by
    have := abs_le.1 (hb x); simp only [u]; constructor <;> linarith [this.1, this.2]
  have heq : ∀ x ∈ ball (0 : R3) (2 * L), u x = 4 * L + x 0 := fun x hx => by
    simp only [u, χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]; rfl
  have hloc : ∀ x ∈ closedBox L, (fun x => u x ^ 2) =ᶠ[𝓝 x] γ := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds (hbox hx)] with z hz
    rw [heq z hz, ← hγ z hz, Real.sq_sqrt ((sq_nonneg L).trans (hγb z).1)]
  have hs : ∀ x ∈ closedBox L, √(u x ^ 2) = 4 * L + x 0 := fun x hx => by
    rw [Real.sqrt_sq (hL.le.trans (hub x).1), heq x (hbox hx)]
  refine ⟨fun x => u x ^ 2, ⟨hu.pow 2, fun x => ⟨pow_le_pow_left₀ hL.le (hub x).1 2,
    pow_le_pow_left₀ (hL.le.trans (hub x).1) (hub x).2 2⟩, ⟨(hu.pow 2).of_le (by norm_num),
    fun x hx => ?_, fun x hx z hz => ?_⟩, 4 * L, fun j => if j = 0 then 1 else 0,
    fun x hx _ => ?_⟩, hs⟩
  · rw [(hloc x hx).fderiv_eq]; exact hγH.grad x hx
  · rw [(hloc x hx).fderiv_eq, (hloc z hz).fderiv_eq]; exact hγH.holder x hx z hz
  · rw [hs x hx]; simp

end Class

end MathlibExt.Analysis.Scattering.AffineLayerFullData3D
