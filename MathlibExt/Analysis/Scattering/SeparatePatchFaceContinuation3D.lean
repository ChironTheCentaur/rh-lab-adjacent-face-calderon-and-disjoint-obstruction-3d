/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D
public import MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D
public import MathlibExt.Analysis.Scattering.SlabFaceAssembly3D
public import MathlibExt.Analysis.Scattering.PartialDataSingleFaceFrontStart3D
public import MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D

/-!
# Separate-patch adjacent-face stability, rung SS3: the output moved to the whole open face

Theorem B geometry: the input patch `V_D` sits on the face `F_D = {x₁ = L/2}`, the output patch
`V_N` on the adjacent face `F_N = {x₀ = L/2}`, the two need not meet, and `√γ = s` is affine
in the layer `σ ≤ ‖x‖_∞ ≤ L/2`. This file proves the first quantitative step of the separate-patch
argument: closeness of the two DtN maps on the output patch `V_N` (data `LocalDtNClose ε`) moves,
with a Hölder loss `ε^θ`, to every output test supported near the whole open face `F_N`, for every
input `g` that vanishes on `∂Q ∩ {x₀ > R₀}`.

## Route

* `exists_slab_current` (Part 1): with `w = s u_g` cut off near `{x₀ = R₀}`, the AH89 sine-series
  slab representative gives one smooth `U`, harmonic on the whole slab `|x₀ - L/2| < (L/2-R₀)/4`
  of `ℝ³` (the edges of the face included), zero on the plane, with `C^k` bounds by `‖g‖_{H¹}`,
  such that the DtN pairing against any `H` supported in `nearN L R₀` is the face integral of
  `H (a + l·x) ∂₀U`. No edge reflection is needed.
* The harmonic lift `V = (a + l·x) ∂₀U - (x₀ - L/2)(l·∇U)` equals that current on the plane and has
  `∂₀V = 0` there; `D = V₁ - V₂` therefore has even Cauchy data on the plane, with `D` small on
  the patch (weak → pointwise through the patch tests, `abs_face_le_of_patch`).
* `front_ball_holder_even`: the half-ball three-ball estimate with even face data and local
  `C²` bounds; `abs_le_of_face_square` chains the smallness along straight segments inside the
  slab to every point of the open face and turns `L²` into pointwise bounds
  (`abs_le_of_local_lipschitz`).
* `abs_le_on_face` puts the rates together (`ε' = Cf ε^{1/4}`, small and large `ε'`), and
  `exists_faceGap_le` integrates against `H`.

## Main result

* `exists_faceGap_le`: constants `K, θ > 0` depending only on `L, σ, m, A, c, C, R₀` and the output
  ball `B(q_N, r_N) ⊆ V_N`, chosen before the conductivities, such that for every pair of affine
  layers, every `ε ∈ (0, 1]` with `LocalDtNClose ε`, every smooth `g` on `V_D` vanishing on
  `∂Q ∩ {x₀ > R₀}` and every smooth `H` with `tsupport H ⊆ nearN L R₀`,
  `|Λ₁(g, H) - Λ₂(g, H)| ≤ K ε^θ ‖g‖_{H¹} ∫_{F_N} |H|`.

The exponent is `θ = t θ₀ / 40` with `θ₀` the half-ball three-ball exponent and `t` the chain
exponent for a fixed number of steps; both depend only on the geometry.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D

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
open MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D
open MathlibExt.Analysis.Scattering.EdgeDipoleImages3D hiding R3
open MathlibExt.Analysis.Scattering.EdgeDtNKernel3D
open MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D
open MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D
open MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D
open MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D
open MathlibExt.Analysis.Scattering.CoreEnergyDuality3D
open MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D
open MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D
open MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D
open MathlibExt.Analysis.Scattering.FaceReflectionWeyl3D

local notation "pdN" => MathlibExt.Analysis.PDE.SchrodingerCarleman3D.pd
local notation "ebN" => MathlibExt.Analysis.PDE.SchrodingerCarleman3D.eb


/-! ## Part 1: the cut-off lift, its slab representative and the current formula -/

section Cutoff

/-- A smooth cut-off in `x₀`: `0` for `x₀ ≤ a`, `1` for `x₀ ≥ b`. -/
def cutX (a b : ℝ) (x : R3) : ℝ := Real.smoothTransition ((x 0 - a) / (b - a))

theorem contDiff_cutX (a b : ℝ) : ContDiff ℝ ∞ (cutX a b) := by
  unfold cutX
  have h0 : ContDiff ℝ ∞ (fun x : R3 => x 0) := by fun_prop
  exact Real.smoothTransition.contDiff.comp ((h0.sub contDiff_const).div_const _)

theorem cutX_eq_zero {a b : ℝ} (hab : a < b) {x : R3} (hx : x 0 ≤ a) : cutX a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem cutX_eq_one {a b : ℝ} (hab : a < b) {x : R3} (hx : b ≤ x 0) : cutX a b x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

theorem cutX_nonneg (a b : ℝ) (x : R3) : 0 ≤ cutX a b x := Real.smoothTransition.nonneg _

theorem cutX_le_one (a b : ℝ) (x : R3) : cutX a b x ≤ 1 := Real.smoothTransition.le_one _

theorem cutX_eventually_one {a b : ℝ} (hab : a < b) {x : R3} (hx : b < x 0) :
    cutX a b =ᶠ[𝓝 x] fun _ => 1 := by
  have hc : Continuous (fun y : R3 => y 0) := (EuclideanSpace.proj (0 : Fin 3)).continuous
  exact Filter.mem_of_superset ((isOpen_lt continuous_const hc).mem_nhds hx)
    fun y hy => cutX_eq_one hab (le_of_lt hy)

end Cutoff

/-- Vanishing at every boundary point gives `VanishesBoxBdryR`. -/
theorem vanishesBoxBdryR_of_bdry {L : ℝ} (hL : 0 < L) {f : R3 → ℝ}
    (hf : ∀ x, IsBoxBdryPoint L x → f x = 0) : VanishesBoxBdryR L f := by
  have hL2 : |L / 2| = L / 2 := abs_of_pos (by linarith)
  have hL2' : |-L / 2| = L / 2 := by rw [neg_div, abs_neg, hL2]
  intro j y hy
  exact ⟨hf _ (AdjacentFaceKernelBound3D.isBoxBdryPoint_boxPoint j hL2 hy),
    hf _ (AdjacentFaceKernelBound3D.isBoxBdryPoint_boxPoint j hL2' hy)⟩

/-- `L²` comparison of value components. -/
theorem norm_h1ValLp_le_of_ae {L : ℝ} {w u : H1Box3 L} {K : ℝ}
    (h : ∀ᵐ x ∂(μBox3 L), |h1c w 0 x| ≤ K * |h1c u 0 x|) :
    ‖h1ValLp L w‖ ≤ K * ‖h1ValLp L u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [valProjCLM.coeFn_compLpL (p := 2) (μ := μBox3 L) w.1,
    valProjCLM.coeFn_compLpL (p := 2) (μ := μBox3 L) u.1, h] with x hw hu hx
  change ‖(valProjCLM.compLpL 2 (μBox3 L) w.1 : R3 → ℝ) x‖ ≤
    K * ‖(valProjCLM.compLpL 2 (μBox3 L) u.1 : R3 → ℝ) x‖
  rw [hw, hu, Real.norm_eq_abs, Real.norm_eq_abs]
  exact hx

/-- The constant of the value bound for the lift. -/
def liftValConst (L c C : ℝ) : ℝ := 1 + L * (1 + C / c)

theorem lift_val_le {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) (hcC : c ≤ C)
    {Am : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous (fun x => Am x i j))
    (hE : IsAnisoElliptic c C Am) (G : H1Box3 L) :
    ‖h1ValLp L (weakAnisoDirichletLift hL hc hA hE G)‖ ≤ liftValConst L c C * boxNorm L G := by
  have h := weakAnisoDirichletLift_val_le hL hc hA hE G
  rw [sqrt_h1ValNormSq] at h
  have hCc : 0 ≤ C / c := div_nonneg (by linarith) hc.le
  have hV0 : 0 ≤ h1ValNormSq L G := by unfold h1ValNormSq; positivity
  have hG0 : 0 ≤ h1GradNormSq L G := by unfold h1GradNormSq; positivity
  have hVN : Real.sqrt (h1ValNormSq L G) ≤ boxNorm L G := Real.sqrt_le_sqrt (by linarith)
  have hGN : Real.sqrt (h1GradNormSq L G) ≤ boxNorm L G := Real.sqrt_le_sqrt (by linarith)
  have := mul_le_mul_of_nonneg_left hGN (by positivity : 0 ≤ L * (1 + C / c))
  unfold liftValConst
  nlinarith


/-! ## Part 2: derivative bounds for the harmonic lift -/

section Bounds

open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D in
theorem normD_pd_le {U : R3 → ℝ} (hU : ContDiff ℝ ∞ U) (j : Fin 3) (k : ℕ) (x : R3) :
    ‖iteratedFDeriv ℝ k (pdN U j) x‖ ≤ ‖iteratedFDeriv ℝ (k + 1) U x‖ := by
  have he : pdN U j = (ContinuousLinearMap.apply ℝ ℝ (ebN j)) ∘ fderiv ℝ U := by
    funext y; rfl
  have hf : ContDiff ℝ k (fderiv ℝ U) := hU.fderiv_right (m := k) (by simp)
  rw [he]
  refine ((ContinuousLinearMap.apply ℝ ℝ (ebN j)).norm_iteratedFDeriv_comp_left
    hf.contDiffAt le_rfl).trans ?_
  have hap : ‖ContinuousLinearMap.apply ℝ ℝ (ebN j)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
    simp only [ContinuousLinearMap.apply_apply]
    refine (T.le_opNorm _).trans ?_
    rw [norm_eb, mul_one, one_mul]
  rw [norm_iteratedFDeriv_fderiv]
  calc _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) U x‖ := mul_le_mul_of_nonneg_right hap (norm_nonneg _)
    _ = _ := one_mul _

/-- The linear part of `aff α l`. -/
def affL (l : Fin 3 → ℝ) : R3 →L[ℝ] ℝ := ∑ j, l j • EuclideanSpace.proj (𝕜 := ℝ) j

theorem aff_eq_affL (α : ℝ) (l : Fin 3 → ℝ) :
    MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D.aff α l = fun x => α + affL l x := by
  funext x
  simp [MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D.aff, affL, smul_eq_mul]

theorem norm_affL_le (l : Fin 3 → ℝ) : ‖affL l‖ ≤ ∑ j, |l j| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun j _ => abs_nonneg _)
    fun v => ?_
  simp only [affL]
  rw [show (∑ j, l j • EuclideanSpace.proj (𝕜 := ℝ) j : R3 →L[ℝ] ℝ) v = ∑ j, l j * v j by simp,
    Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_apply_le_norm3 v j) (abs_nonneg _)

theorem normD_aff_le (α : ℝ) (l : Fin 3 → ℝ) {k : ℕ} (hk : k ≤ 2) (x : R3) :
    ‖iteratedFDeriv ℝ k (MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D.aff α l) x‖ ≤
      |α| + (∑ j, |l j|) * (1 + ‖x‖) := by
  have hS : 0 ≤ ∑ j, |l j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  rw [aff_eq_affL]
  have hfd : fderiv ℝ (fun x : R3 => α + affL l x) = fun _ => affL l := by
    funext y
    rw [fderiv_const_add, ContinuousLinearMap.fderiv]
  interval_cases k
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    have : |affL l x| ≤ (∑ j, |l j|) * ‖x‖ := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_affL_le l) hx)
    nlinarith
  · rw [norm_iteratedFDeriv_one, hfd]
    nlinarith [norm_affL_le l, abs_nonneg α]
  · rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, hfd,
      norm_iteratedFDeriv_one]
    simp only [fderiv_fun_const, Pi.zero_apply, norm_zero]
    positivity

theorem normD_mul_le {f g : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {k : ℕ}
    (hk : k ≤ 2) (x : R3) {P Q : ℝ} (hP : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f x‖ ≤ P)
    (hQ : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g x‖ ≤ Q) :
    ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖ ≤ 4 * P * Q := by
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP 0 (Nat.zero_le _))
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0 (Nat.zero_le _))
  refine (norm_iteratedFDeriv_mul_le hf hg x (by simp)).trans ?_
  calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (k - i) g x‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * P * Q := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h1 := hP i hi'
        have h2 := hQ (k - i) (Nat.sub_le k i)
        have hc : (0 : ℝ) ≤ k.choose i := Nat.cast_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) h2 (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ k * P * Q := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose k
    _ ≤ 4 * P * Q := by
        have : (2 : ℝ) ^ k ≤ 4 := by
          calc (2 : ℝ) ^ k ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hk
            _ = 4 := by norm_num
        nlinarith [mul_nonneg hP0 hQ0]

open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D in
theorem normD_gradDot_le (l : Fin 3 → ℝ) {U : R3 → ℝ} (hU : ContDiff ℝ ∞ U) (k : ℕ) (x : R3)
    {Um : ℝ} (hUm : ‖iteratedFDeriv ℝ (k + 1) U x‖ ≤ Um) :
    ‖iteratedFDeriv ℝ k (gradDot l U) x‖ ≤ (∑ j, |l j|) * Um := by
  have he : gradDot l U = ∑ j, fun y => l j • pdN U j y := by
    funext y; simp [gradDot, smul_eq_mul]
  have hc : ∀ j ∈ (Finset.univ : Finset (Fin 3)), ContDiffAt ℝ k (fun y => l j • pdN U j y) x :=
    fun j _ => (((contDiff_const (c := l j)).smul (contDiff_pd_top hU j)).of_le
      (show ((k : ℕ) : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt
  rw [he, iteratedFDeriv_sum_apply hc]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [iteratedFDeriv_const_smul_apply' ((contDiff_pd_top hU j).of_le
      (show ((k : ℕ) : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((normD_pd_le hU j k x).trans hUm) (abs_nonneg _)

open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D in
/-- Derivative bounds for the lift `V = (α + l·x) ∂₀U - (x₀ - c) (l·∇U)`. -/
theorem normD_liftV_le (c α : ℝ) (l : Fin 3 → ℝ) {U : R3 → ℝ} (hU : ContDiff ℝ ∞ U) {k : ℕ}
    (hk : k ≤ 2) (x : R3) {Um : ℝ} (hUm : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i U x‖ ≤ Um) :
    ‖iteratedFDeriv ℝ k (liftV 0 c α l U) x‖ ≤
      4 * (|α| + (∑ j, |l j|) * (1 + ‖x‖)) * Um +
        4 * (|-c| + (∑ j, |ek 0 j|) * (1 + ‖x‖)) * ((∑ j, |l j|) * Um) := by
  have he : liftV 0 c α l U = (fun y => aff α l y * pdN U 0 y) -
      (fun y => aff (-c) (ek 0) y * gradDot l U y) := by funext y; rfl
  have hkk : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := by simp
  have h1 : ContDiff ℝ ∞ (fun y => aff α l y * pdN U 0 y) :=
    (contDiff_aff α l).mul (contDiff_pd_top hU 0)
  have h2 : ContDiff ℝ ∞ (fun y => aff (-c) (ek 0) y * gradDot l U y) :=
    (contDiff_aff (-c) (ek 0)).mul (contDiff_gradDot l hU)
  rw [he, iteratedFDeriv_sub_apply (h1.of_le hkk).contDiffAt (h2.of_le hkk).contDiffAt]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact normD_mul_le (contDiff_aff α l) (contDiff_pd_top hU 0) hk x
      (fun i hi => normD_aff_le α l (hi.trans hk) x)
      (fun i hi => (normD_pd_le hU 0 i x).trans (hUm (i + 1) (by omega)))
  · exact normD_mul_le (contDiff_aff (-c) (ek 0)) (contDiff_gradDot l hU) hk x
      (fun i hi => normD_aff_le (-c) (ek 0) (hi.trans hk) x)
      (fun i hi => normD_gradDot_le l hU i x (hUm (i + 1) (by omega)))

end Bounds

/-- The output region: points of the box side within `(L/2 - R₀)/4` of the output face
`{x₀ = L/2}`, strictly inside the other four lateral faces. -/
def nearN (L R₀ : ℝ) : Set R3 :=
  {x | |x 0 - L / 2| < (L / 2 - R₀) / 4 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2}


/-- A boundary point of the box in `nearN` lies on the output face. -/
theorem nearN_bdry {L R₀ : ℝ} (hL : 0 < L) (hR₀ : 0 ≤ R₀) {j : Fin 3} {t : ℝ}
    {y : Fin 2 → ℝ} (ht : |t| = L / 2) (hx : boxPoint b3 j t y ∈ nearN L R₀) :
    j = 0 ∧ t = L / 2 := by
  obtain ⟨x, hxdef⟩ : ∃ x, x = boxPoint b3 j t y := ⟨_, rfl⟩
  rw [← hxdef] at hx
  have hj : x j = t := by rw [hxdef]; exact boxPoint_self j t y
  obtain ⟨h0, h1, h2⟩ := hx
  have hside : ∀ k : Fin 3, k ≠ 0 → |x k| < L / 2 := fun k hk => by
    fin_cases k
    · exact absurd rfl hk
    · exact h1
    · exact h2
  by_cases hj0 : j = 0
  · subst hj0
    refine ⟨rfl, ?_⟩
    rw [hj] at h0
    rcases abs_eq (by linarith : 0 ≤ L / 2) |>.1 ht with h | h
    · exact h
    · exfalso; rw [h, abs_lt] at h0; linarith
  · exfalso
    have := hside j hj0
    rw [hj, ht] at this
    exact lt_irrefl _ this

theorem nearN_eq_zero_of_bdry {L R₀ : ℝ} (hL : 0 < L) (hR₀ : 0 ≤ R₀) {f : R3 → ℝ}
    (hf : tsupport f ⊆ nearN L R₀) {j : Fin 3} {t : ℝ} {y : Fin 2 → ℝ} (ht : |t| = L / 2)
    (hjt : j ≠ 0 ∨ t ≠ L / 2) : f (boxPoint b3 j t y) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hx => ?_
  obtain ⟨h1, h2⟩ := nearN_bdry hL hR₀ ht (hf hx)
  rcases hjt with h | h
  · exact h h1
  · exact h h2

section Slab

variable {L σ m A c C : ℝ} {γ s : R3 → ℝ} {a : ℝ} {l : Fin 3 → ℝ}

/-- **The slab current.** For `g` vanishing on `∂Q ∩ {x₀ > R₀}` there is one smooth `U`, harmonic
on the whole slab `|x₀ - L/2| < (L/2 - R₀)/4` of `ℝ³` (edges included), zero on the plane
`x₀ = L/2`, with explicit `C^k` bounds in terms of `‖g‖_{H¹}`, such that the DtN pairing against
every `H` supported in `nearN L R₀` is the face integral of `H (a + l·x) ∂₀U`. -/
theorem exists_slab_current (hL : 0 < L) (hc : 0 < c) (hm : 0 < m)
    (h : AffineLayer L σ m A γ s a l) (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C)
    {R₀ : ℝ} (hσR : σ ≤ R₀) (hR₀ : 0 ≤ R₀) (hR₀L : R₀ < L / 2)
    {g : R3 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ x, IsBoxBdryPoint L x → R₀ < x 0 → g x = 0) :
    ∃ U : R3 → ℝ, ContDiff ℝ ∞ U ∧
      (∀ x : R3, |x 0 - L / 2| < (L / 2 - R₀) / 4 → Δ U x = 0) ∧
      (∀ (k : ℕ) (x : R3), |x 0 - L / 2| < (L / 2 - R₀) / 4 →
        ‖iteratedFDeriv ℝ k U x‖ ≤
          slabCoeffConst L ((R₀ + L / 2) / 2) *
            (A * (liftValConst L c C * boxNorm L (embH1 L hL g (contDiff_one_of_top hg)))) *
              slabSupConst L ((L / 2 - R₀) / 2) k) ∧
      (∀ x : R3, x 0 = L / 2 → U x = 0) ∧
      ∀ H : R3 → ℝ, ∀ hH : ContDiff ℝ ∞ H, tsupport H ⊆ nearN L R₀ →
        weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
            (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH)) =
          ∫ y in boxCube 2 L, H (boxPoint b3 0 (L / 2) y) *
            (affineFn a l (boxPoint b3 0 (L / 2) y) * pdN U 0 (boxPoint b3 0 (L / 2) y)) := by
  -- levels
  set R₁ := (R₀ + L / 2) / 2 with hR₁
  set a₀ := R₀ + (R₁ - R₀) / 3 with ha₀
  set b₀ := R₀ + 2 * (R₁ - R₀) / 3 with hb₀
  have hab : a₀ < b₀ := by rw [ha₀, hb₀, hR₁]; linarith
  have hRa : R₀ < a₀ := by rw [ha₀, hR₁]; linarith
  have hbR : b₀ < R₁ := by rw [hb₀, hR₁]; linarith
  have hR₁L : R₁ < L / 2 := by rw [hR₁]; linarith
  have hR₁lo : -L / 2 ≤ R₁ := by rw [hR₁]; linarith
  have hδ : L / 2 - R₁ = (L / 2 - R₀) / 2 := by rw [hR₁]; ring
  have hcC : c ≤ C := (hb 0).1.trans (hb 0).2
  have hA0 : 0 ≤ A := hm.le.trans ((h.bnd 0).1.trans (h.bnd 0).2)
  -- the lift and `w = s u`
  set G := embH1 L hL g (contDiff_one_of_top hg) with hG
  set u := weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) G
    with hu
  set w := h1MulSmooth L h.contDiff u with hw
  -- the cut-off and the `H¹₀` element `w'`
  set χ := cutX a₀ b₀ with hχdef
  have hχ : ContDiff ℝ 2 χ := (contDiff_cutX a₀ b₀).of_le (by simp)
  have hζ : ContDiff ℝ 2 (fun x => χ x * s x) := hχ.mul h.contDiff
  have he : ContDiff ℝ 2 (fun x => (χ x * s x) * g x) := hζ.mul (hg.of_le (by simp))
  have he_van : VanishesBoxBdryR L (fun x => (χ x * s x) * g x) := by
    refine vanishesBoxBdryR_of_bdry hL fun x hx => ?_
    by_cases hx0 : x 0 ≤ a₀
    · simp [hχdef, cutX_eq_zero hab hx0]
    · simp [hg0 x hx (by linarith [not_le.1 hx0])]
  set w' := h1MulSmooth L hζ (u - G) + embH1 L hL (fun x => (χ x * s x) * g x)
    (he.of_le (by norm_num)) with hw'
  have hw'0 : w' ∈ H10Box3 L hL :=
    (H10Box3 L hL).add_mem (h1MulSmooth_mem_H10 hL hζ
      (weakAnisoDirichletLift_sub_mem hL hc _ _ G)) (embH1_mem_H10Box3 hL he he_van)
  -- `w'` and `w` have the same jets on `{x₀ > b₀}`
  have hjet : ∀ᵐ x ∂(μBox3 L), b₀ < x 0 →
      h1c w' 0 x = h1c w 0 x ∧ ∀ j : Fin 3, h1c w' j.succ x = h1c w j.succ x := by
    filter_upwards [h1c_add_ae (h1MulSmooth L hζ (u - G)) (embH1 L hL _ (he.of_le (by norm_num))),
      h1c_h1MulSmooth_ae L hζ (u - G), h1c_sub_ae L u G, h1c_embH1_ae hL (contDiff_one_of_top hg),
      h1c_embH1_ae hL (he.of_le (by norm_num)), h1c_h1MulSmooth_ae L h.contDiff u]
      with x hadd hmul hsub hGx hex hwx hx
    have hev : χ =ᶠ[𝓝 x] fun _ => 1 := cutX_eventually_one hab hx
    have hb1 : χ x = 1 := hev.self_of_nhds
    have hevζ : (fun y => χ y * s y) =ᶠ[𝓝 x] s :=
      hev.mono fun y hy => by simp only at hy ⊢; rw [hy, one_mul]
    have heve : (fun y => (χ y * s y) * g y) =ᶠ[𝓝 x] fun y => s y * g y :=
      hev.mono fun y hy => by simp only at hy ⊢; rw [hy, one_mul]
    have hgζ : ∀ j, gradVec (fun y => χ y * s y) x j = gradVec s x j := fun j => by
      unfold gradVec; rw [hevζ.fderiv_eq]
    have hge : ∀ j, gradVec (fun y => (χ y * s y) * g y) x j =
        s x * gradVec g x j + g x * gradVec s x j := fun j => by
      have : gradVec (fun y => (χ y * s y) * g y) x j = gradVec (fun y => s y * g y) x j := by
        unfold gradVec; rw [heve.fderiv_eq]
      rw [this, gradVec_mul (h.contDiff.differentiable (by norm_num))
        (hg.differentiable (by simp))]
    refine ⟨?_, fun j => ?_⟩
    · rw [hadd 0, hmul.1, hsub 0, hGx.1, hex.1, hwx.1, hb1]; ring
    · rw [hadd j.succ, hmul.2 j, hsub 0, hsub j.succ, hGx.1, hGx.2 j, hex.2 j, hge j, hgζ j,
        hwx.2 j, hb1]
      ring
  have hjet' : ∀ᵐ x ∂(μBox3 L), x ∈ {x : R3 | b₀ < x 0} →
      ∀ j : Fin 3, h1c w' j.succ x = h1c w j.succ x :=
    hjet.mono fun x hx hxb => (hx hxb).2
  -- the value bound for `w'`
  have hval : ‖h1ValLp L w'‖ ≤ A * (liftValConst L c C * boxNorm L G) := by
    have h1 : ‖h1ValLp L w'‖ ≤ A * ‖h1ValLp L u‖ := by
      refine norm_h1ValLp_le_of_ae ?_
      filter_upwards [h1c_add_ae (h1MulSmooth L hζ (u - G)) (embH1 L hL _ (he.of_le (by norm_num))),
        h1c_h1MulSmooth_ae L hζ (u - G), h1c_sub_ae L u G,
        h1c_embH1_ae hL (contDiff_one_of_top hg), h1c_embH1_ae hL (he.of_le (by norm_num))]
        with x hadd hmul hsub hGx hex
      have e : h1c w' 0 x = (χ x * s x) * h1c u 0 x := by
        rw [hw', hadd 0, hmul.1, hsub 0, hGx.1, hex.1]; ring
      rw [e, abs_mul, abs_mul]
      have h1 : |χ x| ≤ 1 := by
        rw [abs_of_nonneg (cutX_nonneg _ _ _)]; exact cutX_le_one _ _ _
      have h2 : |s x| ≤ A := by
        rw [abs_of_pos (hm.trans_le (h.bnd x).1)]; exact (h.bnd x).2
      have h3 : |χ x| * |s x| ≤ A := by
        calc |χ x| * |s x| ≤ 1 * A := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = A := one_mul A
      exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left (lift_val_le hL hc hcC _ _ G) hA0)
  -- `w'` is weakly harmonic on the slab `{x₀ > R₁}`
  have hharm : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      (∀ x : R3, x 0 ≤ R₁ → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w' (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 := by
    intro φ hφ hφb hφ0
    have hc0 : Continuous (fun y : R3 => y 0) := (EuclideanSpace.proj (0 : Fin 3)).continuous
    have hts : tsupport φ ⊆ {x : R3 | b₀ < x 0} := by
      refine (closure_minimal (fun x hx => ?_) (isClosed_le continuous_const hc0)).trans
        (fun x (hx : R₁ ≤ x 0) => show b₀ < x 0 by linarith)
      by_contra hlt
      exact hx (hφ0 x (not_le.1 hlt).le)
    rw [bilin_one_congr hL hjet' (hφ.of_le (by norm_num)) hts]
    have hcore : ∀ x, supNorm3 x < σ → φ x = 0 := fun x hx => by
      have : x 0 ≤ supNorm3 x := (le_abs_self _).trans (le_max_left _ _)
      exact hφ0 x (by linarith)
    have hlayer := CoreEnergyDuality3D.layerSupported_embH1 hL (hφ.of_le (by norm_num)) hcore
    rw [bilin_mul_lift hL hc hm h hγ hb G hlayer]
    have h0 : embH1 L hL φ (hφ.of_le (by norm_num)) ∈ H10Box3 L hL := embH1_mem_H10Box3 hL hφ hφb
    rw [Finset.sum_eq_zero fun j _ => by rw [bdryForm_eq_zero hL j G h0, mul_zero], add_zero]
    exact weakAnisoDirichletLift_harmonic hL hc _ _ G _ (h1MulSmooth_mem_H10 hL _ h0)
  -- the slab representative
  obtain ⟨Acf, C_A, hCA, hCA0, hAdec, hU, hΔU, hbdU, hU0, hrep, -⟩ :=
    exists_smooth_harmonic_slab_rep hL hR₁lo hR₁L hw'0 hharm
  set U := slabExt L (L / 2 - R₁) Acf with hUdef
  rw [hδ] at hΔU hbdU
  refine ⟨U, hU, fun x hx => hΔU x (by linarith), fun k x hx => ?_, hU0, ?_⟩
  · refine (hbdU k x (by linarith)).trans ?_
    rw [hCA]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hval (slabCoeffConst_nonneg hL hR₁L)) ?_
    exact slabSupConst_nonneg hL _ k
  -- the current formula
  intro H hH hHs
  have hδ4 : 0 < (L / 2 - R₀) / 4 := by linarith
  have hnear_slab : ∀ x ∈ nearN L R₀, |x 0 - L / 2| < (L / 2 - R₀) / 4 := fun x hx => hx.1
  have hnear_b : ∀ x ∈ nearN L R₀, b₀ < x 0 := fun x hx => by
    have := (abs_lt.1 hx.1).1
    rw [hb₀, hR₁]; linarith
  have hnear_core : ∀ x ∈ nearN L R₀, σ < supNorm3 x := fun x hx => by
    have := (abs_lt.1 hx.1).1
    have : x 0 ≤ supNorm3 x := (le_abs_self _).trans (le_max_left _ _)
    linarith
  have hcore : ∀ {f : R3 → ℝ}, tsupport f ⊆ nearN L R₀ → ∀ x, supNorm3 x < σ → f x = 0 :=
    fun {f} hf x hx => image_eq_zero_of_notMem_tsupport fun h' => by
      linarith [hnear_core x (hf h')]
  have hH1 : ContDiff ℝ 1 H := contDiff_one_of_top hH
  set Ft : R3 → ℝ := fun x => affineFn a l x * H x with hFtdef
  have hFt : ContDiff ℝ ∞ Ft := (contDiff_affineFun a l).mul hH
  have hFt2 : ContDiff ℝ 2 Ft := hFt.of_le (by simp)
  have hU2 : ContDiff ℝ 2 U := hU.of_le (by simp)
  have hFts : tsupport Ft ⊆ nearN L R₀ := tsupport_mul_subset_right.trans hHs
  have hFtsb : tsupport Ft ⊆ {x : R3 | b₀ < x 0} := fun x hx => hnear_b x (hFts hx)
  have hbdd : Bornology.IsBounded (nearN L R₀) := by
    refine (Metric.isBounded_closedBall (x := (0 : R3)) (r := 2 * L)).subset fun x hx => ?_
    rw [mem_closedBall, dist_zero_right]
    refine (norm_le_two_supNorm3 x).trans ?_
    have h0 := (abs_lt.1 hx.1)
    have : supNorm3 x ≤ L := max_le (abs_le.2 ⟨by linarith, by linarith⟩)
      (max_le (by linarith [hx.2.1]) (by linarith [hx.2.2]))
    linarith
  have hFtc : HasCompactSupport Ft :=
    (hbdd.subset hFts).isCompact_closure.of_isClosed_subset (isClosed_tsupport _) subset_closure
  -- step a: the pairing is the plain energy of `w` against `s H`
  have hlayF := CoreEnergyDuality3D.layerSupported_embH1 hL (contDiff_one_of_top hFt)
    (hcore hFts)
  have hinv : h1MulSmooth L (h.inv_contDiff hm) (embH1 L hL Ft (contDiff_one_of_top hFt)) =
      embH1 L hL H hH1 := by
    have e1 := CoreEnergyDuality3D.h1MulSmooth_embH1_layer hL h hH1 (hcore hHs)
    have e2 : embH1 L hL Ft (contDiff_one_of_top hFt) =
        h1MulSmooth L h.contDiff (embH1 L hL H hH1) := by rw [e1]; rfl
    rw [e2]
    exact CoreEnergyDuality3D.h1MulSmooth_inv_mul h.contDiff (h.ne_zero hm) _
  have hgFv : ∀ x, IsBoxBdryPoint L x → g x * Ft x = 0 := fun x hx => by
    by_cases hxt : x ∈ tsupport Ft
    · rw [hg0 x hx (by linarith [hnear_b x (hFts hxt)]), zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hxt, mul_zero]
  have hbd : ∀ j, bdryForm j G (embH1 L hL Ft (contDiff_one_of_top hFt)) = 0 := fun j => by
    have hgF : ContDiff ℝ 2 (fun x => g x * Ft x) := (hg.mul hFt).of_le (by simp)
    have hgFv' : VanishesBoxBdryR L (fun x => g x * Ft x) := vanishesBoxBdryR_of_bdry hL hgFv
    have h1 := integral_weakGrad_eq_zero (embH1 L hL (fun _ => (1 : ℝ)) contDiff_const) hgF hgFv' j
    rw [← h1]
    unfold bdryForm
    refine integral_congr_ae ?_
    filter_upwards [h1c_embH1_ae hL (contDiff_one_of_top hg),
      h1c_embH1_ae hL (contDiff_one_of_top hFt),
      h1c_embH1_ae hL (contDiff_const : ContDiff ℝ 1 (fun _ : R3 => (1 : ℝ)))] with x e1 e2 e3
    simp only [h1c] at e1 e2 e3 ⊢
    rw [e1.1, e1.2 j, e2.1, e2.2 j, e3.1, e3.2 j,
      gradVec_mul (hg.differentiable (by simp)) (hFt.differentiable (by simp))]
    simp [gradVec]
    ring
  have hstepA : weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) G
      (embH1 L hL H hH1) =
        h1AnisoBilin L (fun _ => 1) w (embH1 L hL Ft (contDiff_one_of_top hFt)) := by
    rw [bilin_mul_lift hL hc hm h hγ hb G hlayF, hinv,
      Finset.sum_eq_zero fun j _ => by rw [hbd j, mul_zero], add_zero]
  -- step d: on the box side of `nearN`, `U` is `w'`
  have hSm : MeasurableSet (boxSetND b3 L ∩ {x : R3 | (R₁ + L / 2) / 2 < x 0}) :=
    (measurableSet_boxSetND b3 L).inter
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
  have hstepD : ∫ x in boxSetND b3 L, val0 w' x * Δ Ft x = ∫ x in boxSetND b3 L, U x * Δ Ft x := by
    have hae1 := (ae_restrict_iff' hSm).1 hrep
    refine (setIntegral_congr_ae (measurableSet_boxSetND b3 L) ?_)
    filter_upwards [hae1] with x hx hxb
    by_cases hxt : x ∈ tsupport Ft
    · have hx0 := (abs_lt.1 (hnear_slab x (hFts hxt))).1
      have hlt : (R₁ + L / 2) / 2 < x 0 := by rw [hR₁]; linarith
      change (w'.1 x : EuclideanSpace ℝ (Fin 4)) 0 * Δ Ft x = _
      rw [hx ⟨hxb, hlt⟩]
    · rw [laplacian_eq_zero_of_notMem_tsupport hxt, mul_zero, mul_zero]
  -- step e: Green's identity on the box, twice
  have hL2 : |L / 2| = L / 2 := abs_of_pos (by linarith)
  have hL2' : |-L / 2| = L / 2 := by rw [neg_div, abs_neg, hL2]
  have hi : ∀ {f : R3 → ℝ}, Continuous f → IntegrableOn f (boxSetND b3 L) := fun hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have g1 := box_greens_first_identity_R3 hL hFt2 hU2
  have g2 := box_greens_first_identity_R3 hL hU2 hFt2
  have hz1 : ∀ x, Ft x * (∑ j : Fin 3, gradVec (fun z => gradVec U z j) x j) = 0 := fun x => by
    by_cases hx : x ∈ tsupport Ft
    · have : (∑ j : Fin 3, gradVec (fun z => gradVec U z j) x j) = 0 := by
        rw [show (∑ j : Fin 3, gradVec (fun z => gradVec U z j) x j) = lapR U x from rfl,
          lapR_eq_laplacian hU2, hΔU x (by have := hnear_slab x (hFts hx); linarith)]
      rw [this, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hface1 : (∑ j : Fin 3, ∫ y in boxCube 2 L,
      (Ft (boxPoint b3 j (L / 2) y) * gradVec U (boxPoint b3 j (L / 2) y) j -
        Ft (boxPoint b3 j (-L / 2) y) * gradVec U (boxPoint b3 j (-L / 2) y) j)) =
      ∫ y in boxCube 2 L, Ft (boxPoint b3 0 (L / 2) y) * gradVec U (boxPoint b3 0 (L / 2) y) 0 := by
    have hz : ∀ j : Fin 3, ∫ y in boxCube 2 L,
        (Ft (boxPoint b3 j (L / 2) y) * gradVec U (boxPoint b3 j (L / 2) y) j -
          Ft (boxPoint b3 j (-L / 2) y) * gradVec U (boxPoint b3 j (-L / 2) y) j) =
        if j = 0 then ∫ y in boxCube 2 L,
          Ft (boxPoint b3 0 (L / 2) y) * gradVec U (boxPoint b3 0 (L / 2) y) 0 else 0 := by
      intro j
      split_ifs with hj
      · subst hj
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only
        rw [nearN_eq_zero_of_bdry hL hR₀ hFts hL2' (Or.inr (by linarith)), zero_mul, sub_zero]
      · refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
        simp only [Pi.zero_apply]
        rw [nearN_eq_zero_of_bdry hL hR₀ hFts hL2 (Or.inl hj),
          nearN_eq_zero_of_bdry hL hR₀ hFts hL2' (Or.inl hj)]
        ring
    rw [Fin.sum_univ_three, hz 0, hz 1, hz 2]
    simp
  have hface2 : (∑ j : Fin 3, ∫ y in boxCube 2 L,
      (U (boxPoint b3 j (L / 2) y) * gradVec Ft (boxPoint b3 j (L / 2) y) j -
        U (boxPoint b3 j (-L / 2) y) * gradVec Ft (boxPoint b3 j (-L / 2) y) j)) = 0 := by
    have hpt : ∀ (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ), |t| = L / 2 →
        U (boxPoint b3 j t y) * gradVec Ft (boxPoint b3 j t y) j = 0 := by
      intro j t y ht
      by_cases hx : boxPoint b3 j t y ∈ tsupport Ft
      · obtain ⟨hj, htt⟩ := nearN_bdry hL hR₀ ht (hFts hx)
        subst hj
        rw [hU0 _ (by rw [boxPoint_self, htt]), zero_mul]
      · rw [CoreEnergyDuality3D.gradVec_eq_zero_of_eventuallyEq
          (notMem_tsupport_iff_eventuallyEq.1 hx), mul_zero]
    refine Finset.sum_eq_zero fun j _ => integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    simp only [Pi.zero_apply]
    rw [hpt j _ y hL2, hpt j _ y hL2', sub_zero]
  have hcU : ∀ j, Continuous (fun x => gradVec U x j) := fun j =>
    continuous_gradVec_coord_h1 (hU.of_le (by simp)) j
  have hcF : ∀ j, Continuous (fun x => gradVec Ft x j) := fun j =>
    continuous_gradVec_coord_h1 (hFt.of_le (by simp)) j
  have hlap : ∀ x, (∑ j : Fin 3, gradVec (fun z => gradVec Ft z j) x j) = Δ Ft x := fun x => by
    rw [show (∑ j : Fin 3, gradVec (fun z => gradVec Ft z j) x j) = lapR Ft x from rfl,
      lapR_eq_laplacian hFt2]
  have e1 : ∫ x in boxSetND b3 L, ∑ j : Fin 3, gradVec Ft x j * gradVec U x j =
      ∫ y in boxCube 2 L, Ft (boxPoint b3 0 (L / 2) y) * gradVec U (boxPoint b3 0 (L / 2) y) 0 := by
    rw [← hface1, ← g1]
    congr 1
    funext x
    rw [hz1 x, zero_add]
  have e2 : ∫ x in boxSetND b3 L, U x * Δ Ft x =
      -∫ x in boxSetND b3 L, ∑ j : Fin 3, gradVec Ft x j * gradVec U x j := by
    have e2' : ∫ x in boxSetND b3 L, (U x * Δ Ft x + ∑ j : Fin 3, gradVec U x j * gradVec Ft x j) =
        0 := by
      rw [← hface2, ← g2]; congr 1; funext x; rw [hlap]
    rw [integral_add (f := fun x => U x * Δ Ft x)
      (g := fun x => ∑ j : Fin 3, gradVec U x j * gradVec Ft x j)
      (hi (hU.continuous.mul (continuous_laplacian_real hFt2)))
      (hi (continuous_finsetSum _ fun j _ => (hcU j).mul (hcF j)))] at e2'
    have hA : ∫ x in boxSetND b3 L, ∑ j : Fin 3, gradVec U x j * gradVec Ft x j =
        ∫ x in boxSetND b3 L, ∑ j : Fin 3, gradVec Ft x j * gradVec U x j := by
      congr 1; funext x; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    linarith
  -- assemble
  rw [hstepA, ← bilin_one_congr hL hjet' (contDiff_one_of_top hFt) hFtsb,
    show h1AnisoBilin L (fun _ => 1) w' (embH1 L hL Ft (contDiff_one_of_top hFt)) =
      -∫ x in boxSetND b3 L, val0 w' x * Δ Ft x by
        rw [integral_box_mul_laplacian_eq_neg_bilin hL hw'0 hFt hFtc, neg_neg],
    hstepD, e2, neg_neg, e1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hpd : ∀ x, pdN U 0 x = gradVec U x 0 := fun x => rfl
  simp only [hFtdef, hpd]
  ring

end Slab

open MathlibExt.Analysis.Scattering.PartialDataSingleFaceHalfBallThreeBall3D
  MathlibExt.Analysis.Scattering.PartialDataSingleFaceBoundaryGreen3D
  MathlibExt.Analysis.Scattering.PartialDataSingleFaceHalfBallHolder3D in
/-- `front_ball_holder` with even face data (`|U| ≤ ε`, `|∂₀ U| ≤ ε` on the face square) and the
`C²` bound asked only on the box `L/2 - r₃ ≤ x₀ ≤ L/2`, `|x₁|, |x₂| ≤ r₃`. -/
theorem front_ball_holder_even {L : ℝ} {U : R3 → ℝ} (hU : ContDiff ℝ ∞ U) {R d r₂ r₃ ρ ε K : ℝ}
    (hΔ : ∀ x : R3, L / 2 - R < x 0 → x 0 < L / 2 → Δ U x = 0)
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
      rw [hu_def, laplacian_comp_slabChart]
      exact hΔ _ (by rw [slabChart_apply_zero]; linarith) (by rw [slabChart_apply_zero]; linarith))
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

/-! ## A local `L²`-to-pointwise bound -/

/-- A `C¹` function whose derivative is bounded by `Λ` on `ball z ρ` is `Λ`-Lipschitz there. -/
theorem abs_sub_le_of_fderiv_le {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) {z : R3} {ρ Λ : ℝ}
    (hb : ∀ y ∈ ball z ρ, ‖fderiv ℝ f y‖ ≤ Λ) (hz : z ∈ ball z ρ) {y : R3} (hy : y ∈ ball z ρ) :
    |f z - f y| ≤ Λ * ‖z - y‖ := by
  have hd : ∀ x ∈ ball z ρ, DifferentiableAt ℝ f x := fun x _ =>
    (hf.differentiable (by simp)) x
  have := (convex_ball z ρ).norm_image_sub_le_of_norm_fderiv_le hd hb hy hz
  rwa [Real.norm_eq_abs] at this

/-- **Local `L²` → pointwise.** If `f` is `Λ`-Lipschitz from `z` on `ball z ρ` and
`∫_{B̄(z, ρ)} f² ≤ I`, then `|f z| ≤ (8 Λ³ I)^{1/5} + √(I / ρ³)`. -/
theorem abs_le_of_local_lipschitz {f : R3 → ℝ} (hcont : Continuous f) {z : R3} {Λ ρ I : ℝ}
    (hΛ : 0 < Λ) (hρ : 0 < ρ) (hf : ∀ y ∈ ball z ρ, |f z - f y| ≤ Λ * ‖z - y‖)
    (hI : ∫ y in closedBall z ρ, f y ^ 2 ≤ I) :
    |f z| ≤ (8 * Λ ^ 3 * I) ^ (1 / 5 : ℝ) + Real.sqrt (I / ρ ^ 3) := by
  have hint := integrableOn_sq_closedBall hcont z ρ
  have hI0 : 0 ≤ I :=
    (setIntegral_nonneg measurableSet_closedBall fun y _ => sq_nonneg (f y)).trans hI
  set m := |f z| with hm_def
  have hA : 0 ≤ (8 * Λ ^ 3 * I) ^ (1 / 5 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hB : 0 ≤ Real.sqrt (I / ρ ^ 3) := Real.sqrt_nonneg _
  rcases (abs_nonneg (f z)).eq_or_lt with h0 | h0
  · rw [hm_def, ← h0]; positivity
  have hm : 0 < m := h0
  -- on a ball where `|f| ≥ m / 2`, the mass is at least `(m/2)² vol`
  have hmass : ∀ r, 0 < r → r ≤ ρ → (∀ y ∈ ball z r, m / 2 ≤ |f y|) →
      (m / 2) ^ 2 * (4 * Real.pi / 3 * r ^ 3) ≤ I := fun r hr hrρ hlow => by
    have hvol : (volume : Measure R3).real (ball z r) = 4 * Real.pi / 3 * r ^ 3 := by
      rw [Measure.real, volume_ball_R3 z hr.le, ENNReal.toReal_ofReal (by positivity)]
    calc (m / 2) ^ 2 * (4 * Real.pi / 3 * r ^ 3) = ∫ _ in ball z r, (m / 2) ^ 2 := by
          rw [setIntegral_const, hvol, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in ball z r, f y ^ 2 :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            (hint.mono_set ((ball_subset_ball hrρ).trans ball_subset_closedBall))
            measurableSet_ball fun y hy => by
              rw [← sq_abs (f y)]; exact pow_le_pow_left₀ (by positivity) (hlow y hy) 2
      _ ≤ ∫ y in closedBall z ρ, f y ^ 2 :=
          setIntegral_mono_set hint (ae_of_all _ fun y => sq_nonneg _)
            (ae_of_all _ ((ball_subset_ball hrρ).trans ball_subset_closedBall))
      _ ≤ I := hI
  have hpi : 3 ≤ Real.pi := Real.pi_gt_three.le
  by_cases hcase : m ≤ 2 * Λ * ρ
  · set r := m / (2 * Λ) with hr_def
    have hr : 0 < r := by positivity
    have hrρ : r ≤ ρ := by rw [hr_def, div_le_iff₀ (by positivity)]; linarith
    have hlow : ∀ y ∈ ball z r, m / 2 ≤ |f y| := fun y hy => by
      have h1 : ‖z - y‖ < r := by rw [← dist_eq_norm, dist_comm]; exact hy
      have h2 := hf y ((ball_subset_ball hrρ) hy)
      have h3 : Λ * ‖z - y‖ ≤ m / 2 := by
        have := mul_le_mul_of_nonneg_left h1.le hΛ.le
        refine this.trans (le_of_eq ?_)
        rw [hr_def]; field_simp
      have := abs_sub_abs_le_abs_sub (f z) (f y)
      linarith
    have h := hmass r hr hrρ hlow
    have hid : 8 * Λ ^ 3 * ((m / 2) ^ 2 * (4 * Real.pi / 3 * r ^ 3)) = Real.pi / 3 * m ^ 5 := by
      rw [hr_def]; field_simp; ring
    have h5 : m ^ 5 ≤ 8 * Λ ^ 3 * I := by
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 8 * Λ ^ 3)
      rw [hid] at h'
      have : m ^ 5 ≤ Real.pi / 3 * m ^ 5 :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      linarith
    have h6 := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    have e1 : (m ^ 5) ^ (1 / 5 : ℝ) = m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]; norm_num
    rw [e1] at h6
    linarith
  · push Not at hcase
    have hlow : ∀ y ∈ ball z ρ, m / 2 ≤ |f y| := fun y hy => by
      have h1 : ‖z - y‖ < ρ := by rw [← dist_eq_norm, dist_comm]; exact hy
      have h2 := hf y hy
      have h3 : Λ * ‖z - y‖ ≤ m / 2 := by
        have := mul_le_mul_of_nonneg_left h1.le hΛ.le
        linarith
      have := abs_sub_abs_le_abs_sub (f z) (f y)
      linarith
    have h := hmass ρ hρ le_rfl hlow
    have h2 : m ^ 2 ≤ I / ρ ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg m, pow_pos hρ 3]
    have := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq hm.le] at this
    linarith

/-! ## Weak to pointwise on the output face -/

theorem bp_finTwoArrow_symm (L : ℝ) (p : ℝ × ℝ) :
    boxPoint b3 0 (L / 2) (MeasurableEquiv.finTwoArrow.symm p) = faceAt L p := by
  ext k
  fin_cases k
  all_goals (rw [boxPoint_b3_coord]; simp [faceAt])

theorem setIntegral_boxCube_two (L : ℝ) (G : (Fin 2 → ℝ) → ℝ) :
    ∫ y in boxCube 2 L, G y =
      ∫ p in Ioc (-L / 2) (L / 2) ×ˢ Ioc (-L / 2) (L / 2),
        G (MeasurableEquiv.finTwoArrow.symm p) := by
  have hpre : (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹'
      (Ioc (-L / 2) (L / 2) ×ˢ Ioc (-L / 2) (L / 2)) = boxCube 2 L := by
    ext y
    simp [boxCube, MeasurableEquiv.finTwoArrow_apply, Fin.forall_fin_two]
  have h := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.finTwoArrow).measurableEmbedding
    (fun p => G (MeasurableEquiv.finTwoArrow.symm p)) (Ioc (-L / 2) (L / 2) ×ˢ Ioc (-L / 2) (L / 2))
  rw [hpre] at h
  simp only [MeasurableEquiv.symm_apply_apply] at h
  exact h

theorem setIntegral_Ioc_bumpTest {L r y : ℝ} (hr : 0 < r) (h1 : -L / 2 ≤ y - r)
    (h2 : y + r ≤ L / 2) : ∫ t in Ioc (-L / 2) (L / 2), bumpTest r y t = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_]
  · exact integral_bumpTest hr y
  refine SlabFacePairing3D.bumpTest_eq_zero hr ?_
  simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
  rcases ht with ht | ht
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

/-- **Weak → pointwise on the face.** If the face integral of `F` against the patch test of
radius `r` centred at `y₀` is at most `η`, and `F` moves by at most `Λ` on the face square of
radius `r` at `y₀`, then `|F(L/2, y₀)| ≤ η + Λ`. -/
theorem abs_face_le_of_patch {F : R3 → ℝ} (hF : Continuous F) {L R₀' r η Λ : ℝ}
    (hR₀' : R₀' < L / 2) (hr : 0 < r) {y₀ : ℝ × ℝ}
    (h11 : -L / 2 ≤ y₀.1 - r) (h12 : y₀.1 + r ≤ L / 2) (h21 : -L / 2 ≤ y₀.2 - r)
    (h22 : y₀.2 + r ≤ L / 2)
    (hLip : ∀ y : ℝ × ℝ, |y.1 - y₀.1| ≤ r → |y.2 - y₀.2| ≤ r →
      |F (faceAt L y) - F (faceAt L y₀)| ≤ Λ)
    (hη : |∫ y in boxCube 2 L, patchTest L R₀' y₀ r (boxPoint b3 0 (L / 2) y) *
      F (boxPoint b3 0 (L / 2) y)| ≤ η) :
    |F (faceAt L y₀)| ≤ η + Λ := by
  have hb := abs_sub_setIntegral_bump_le (a := -L / 2) (b := L / 2)
    (h := fun p => F (faceAt L p)) (hF.comp (continuous_faceAt L))
    (((contDiff_bumpTest r y₀.1).continuous)) ((contDiff_bumpTest r y₀.2).continuous)
    (bumpTest_nonneg hr y₀.1) (bumpTest_nonneg hr y₀.2) (y₀ := y₀) (r := r)
    (fun t ht => SlabFacePairing3D.bumpTest_eq_zero hr ht.le)
    (fun t ht => SlabFacePairing3D.bumpTest_eq_zero hr ht.le)
    (setIntegral_Ioc_bumpTest hr h11 h12) (setIntegral_Ioc_bumpTest hr h21 h22) hLip
  have heq : ∫ y in boxCube 2 L, patchTest L R₀' y₀ r (boxPoint b3 0 (L / 2) y) *
      F (boxPoint b3 0 (L / 2) y) = ∫ p in Ioc (-L / 2) (L / 2) ×ˢ Ioc (-L / 2) (L / 2),
        F (faceAt L p) * bumpTest r y₀.1 p.1 * bumpTest r y₀.2 p.2 := by
    rw [setIntegral_boxCube_two]
    refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun p _ => ?_
    simp only [bp_finTwoArrow_symm, patchTest]
    have h0 : faceAt L p 0 = L / 2 := by simp [faceAt]
    have h1 : faceAt L p 1 = p.1 := by simp [faceAt]
    have h2 : faceAt L p 2 = p.2 := by simp [faceAt]
    rw [h0, h1, h2, patchCutoff_face hR₀']
    ring
  rw [heq] at hη
  have := abs_sub_abs_le_abs_sub (F (faceAt L y₀)) (∫ p in Ioc (-L / 2) (L / 2) ×ˢ
    Ioc (-L / 2) (L / 2), F (faceAt L p) * bumpTest r y₀.1 p.1 * bumpTest r y₀.2 p.2)
  linarith

/-! ## The continuation along the output face -/

/-- The half-ball constant of `front_ball_holder_even` at scale `u` (radii `u/8, u/2, 3u/4`,
target `3u/8`), with `K = KD`. -/
def ssHc (u KD : ℝ) : ℝ :=
  max (faceHolderConst 2 (u / 8) (u / 2) (3 * u / 4) (3 * u / 8) (KD * (3 * u / 4 + 1))
    ((KD * (3 * u / 4 + 1)) ^ 2 * volume.real (closedBall (frontCentre (u / 8)) (3 * u / 4)))
    (volume.real (closedBall (frontCentre (u / 8)) (u / 2)))) 0

/-- The three-ball exponent of the half balls at scale `u`. -/
def ssExp (u : ℝ) : ℝ := threeBallExponent (u / 8) (u / 2) (3 * u / 4)

/-- The smallness threshold for the face data at scale `u`. -/
def ssSmall (u KD : ℝ) : ℝ :=
  min 1 (min ((3 * u / 8) / 2) (1 / (capConst 2 (u / 8) (KD * (3 * u / 4 + 1))
    (volume.real (closedBall (frontCentre (u / 8)) (u / 2))) + 1)) ^ 2)

/-- The number of chain steps. -/
def ssSteps (L u : ℝ) : ℕ := ⌈2 * L / (u / 40)⌉₊ + 1

/-- The chain exponent. -/
def ssT (L u : ℝ) : ℝ := chainExponent ^ ssSteps L u

/-- The `L²` ceiling of a chain ball. -/
def ssM (u KD : ℝ) : ℝ := KD ^ 2 * (4 * Real.pi / 3 * (3 * (u / 40)) ^ 3)

theorem coord_mem_uIcc_of_mem_segment {a b s : R3} (hs : s ∈ segment ℝ a b) (i : Fin 3) :
    s i ∈ uIcc (a i) (b i) := by
  rw [← segment_eq_uIcc]
  obtain ⟨s', t', hs', ht', hst, rfl⟩ := hs
  exact ⟨s', t', hs', ht', hst, by simp⟩

theorem abs_lt_of_mem_uIcc {x y t B : ℝ} (ht : t ∈ uIcc x y) (hx : |x| < B) (hy : |y| < B) :
    |t| < B := by
  rw [mem_uIcc] at ht
  rw [abs_lt] at hx hy ⊢
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

theorem abs_le_ssSmall {u KD ε : ℝ} (hu : 0 < u) (hKD : 0 ≤ KD) (h : ε ≤ ssSmall u KD) :
    ε ≤ 1 ∧ u / 8 + Real.sqrt ε < u / 2 ∧
      (capConst 2 (u / 8) (KD * (3 * u / 4 + 1))
        (volume.real (closedBall (frontCentre (u / 8)) (u / 2))) + 1) * Real.sqrt ε ≤ 1 := by
  set cap := capConst 2 (u / 8) (KD * (3 * u / 4 + 1))
    (volume.real (closedBall (frontCentre (u / 8)) (u / 2)))
  have hcap : 0 ≤ cap := by
    unfold cap capConst
    have : 0 ≤ volume.real (closedBall (frontCentre (u / 8)) (u / 2)) := measureReal_nonneg
    positivity
  set m := min ((3 * u / 8) / 2) (1 / (cap + 1)) with hm_def
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  have h1 : ε ≤ 1 := h.trans (min_le_left _ _)
  have h2 : ε ≤ m ^ 2 := h.trans (min_le_right _ _)
  have hs : Real.sqrt ε ≤ m := by
    rw [show m = Real.sqrt (m ^ 2) from (Real.sqrt_sq hm0.le).symm]; exact Real.sqrt_le_sqrt h2
  refine ⟨h1, ?_, ?_⟩
  · have := min_le_left ((3 * u / 8) / 2) (1 / (cap + 1)); linarith
  · have h3 : Real.sqrt ε ≤ 1 / (cap + 1) := hs.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h3
    linarith

/-- **The core continuation.** `D` is harmonic on the slab `|x₀ - L/2| < w`, `C²`-bounded by
`KD` on its part with `|x₁|, |x₂| < L`, has `∂₀ D = 0` on the plane `x₀ = L/2`, and
`|D| ≤ ε'` on the face square of half-side `3u/4` at `(q₁, q₂)`. For `ε'` below the threshold
`ssSmall u KD`, at every point `z` of the open face,
`|D z| ≤ (8 KD³ I)^{1/5} + √(I/ρ³)` with `ρ = u/40` and
`I = (ssHc · ε'^{θ₀/2})^t · ssM^{1-t}`. -/
theorem abs_le_of_face_square {D : R3 → ℝ} (hD : ContDiff ℝ ∞ D) {L w u KD ε' : ℝ} {q : R3}
    (hL : 0 < L) (hu : 0 < u) (huw : 8 * u ≤ w) (hwL : w ≤ L)
    (hq1 : |q 1| + u < L / 2) (hq2 : |q 2| + u < L / 2)
    (hΔ : ∀ x : R3, |x 0 - L / 2| < w → Δ D x = 0)
    (hbd : ∀ x : R3, |x 0 - L / 2| < w → |x 1| < L → |x 2| < L → ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k D x‖ ≤ KD)
    (hKD : 0 < KD)
    (hpd : ∀ x : R3, x 0 = L / 2 → fderiv ℝ D x (EuclideanSpace.single 0 1) = 0)
    (hface : ∀ y : ℝ × ℝ, |y.1 - q 1| ≤ 3 * u / 4 → |y.2 - q 2| ≤ 3 * u / 4 →
      |D (faceAt L y)| ≤ ε')
    (hε' : 0 < ε') (hsm : ε' ≤ ssSmall u KD)
    {z : R3} (hz0 : z 0 = L / 2) (hz1 : |z 1| < L / 2) (hz2 : |z 2| < L / 2) :
    |D z| ≤ (8 * KD ^ 3 * ((ssHc u KD * ε' ^ (ssExp u / 2)) ^ ssT L u *
        ssM u KD ^ (1 - ssT L u))) ^ (1 / 5 : ℝ) +
      Real.sqrt ((ssHc u KD * ε' ^ (ssExp u / 2)) ^ ssT L u * ssM u KD ^ (1 - ssT L u) /
        (u / 40) ^ 3) := by
  obtain ⟨hε'1, hdr, hsmall⟩ := abs_le_ssSmall hu hKD.le hsm
  set ρc := u / 40 with hρc
  have hρc0 : 0 < ρc := by positivity
  set v : R3 := WithLp.toLp 2 ![0, q 1, q 2] with hv
  have hv0 : ∀ x : R3, (v + x) 0 = x 0 := fun x => by simp [hv]
  have hv1 : ∀ x : R3, (v + x) 1 = q 1 + x 1 := fun x => by simp [hv]
  have hv2 : ∀ x : R3, (v + x) 2 = q 2 + x 2 := fun x => by simp [hv]
  set D' : R3 → ℝ := fun x => D (v + x) with hD'
  have hD'c : ContDiff ℝ ∞ D' := hD.comp (contDiff_const.add contDiff_id)
  have hreg : ∀ x : R3, |x 0 - L / 2| < w → |x 1| < L → |x 2| < L → ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k D x‖ ≤ KD := hbd
  -- the front ball, in the translated picture
  have hF := front_ball_holder_even (L := L) (U := D') hD'c (R := w) (d := u / 8) (r₂ := u / 2)
    (r₃ := 3 * u / 4) (ρ := 3 * u / 8) (ε := ε') (K := KD)
    (fun x h1 h2 => by
      rw [hD', laplacian_comp_add_left]
      exact hΔ _ (by rw [hv0, abs_lt]; constructor <;> linarith))
    (fun x hx0 hx1 hx2 => by
      have hface' : v + x = faceAt L (q 1 + x 1, q 2 + x 2) := by
        ext i; fin_cases i <;> simp [hv, faceAt, hx0]
      refine ⟨?_, ?_⟩
      · change |D (v + x)| ≤ ε'
        rw [hface']
        exact hface _ (by simpa using hx1) (by simpa using hx2)
      · rw [hD', fderiv_comp_add_left, hpd _ (by rw [hv0]; exact hx0), abs_zero]
        exact hε'.le)
    (fun x h1 h2 h3 h4 k hk => by
      rw [hD', iteratedFDeriv_comp_add_left]
      refine hbd _ (by rw [hv0, abs_lt]; constructor <;> linarith) ?_ ?_ k hk
      · rw [hv1]; have := abs_add_le (q 1) (x 1); linarith
      · rw [hv2]; have := abs_add_le (q 2) (x 2); linarith)
    (by positivity) hdr (by linarith) (by linarith) (by positivity) (by linarith) hε' hε'1
    hKD.le hsmall (x₀ := frontPoint (L / 2 - 9 * ρc)) (ρf := ρc)
    (fun x hx => by
      have h := abs_coord_le_dist x (frontPoint (L / 2 - 9 * ρc)) 0
      simp only [frontPoint] at h
      have hx' := mem_closedBall.1 hx
      refine ⟨by
        have := (abs_le.1 (h.trans hx')).2
        simp at this; linarith, ?_⟩
      rw [← slabChart_symm_frontPoint L (u / 8), (slabChart L).symm.dist_eq]
      refine (dist_triangle x (frontPoint (L / 2 - 9 * ρc)) _).trans ?_
      rw [dist_frontPoint, abs_of_nonpos (by linarith)]
      linarith)
  set δ₀ := ssHc u KD * ε' ^ (ssExp u / 2) with hδ₀
  have hδ₀0 : 0 ≤ δ₀ := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hε'.le _)
  have hF' : ∫ x in closedBall (frontPoint (L / 2 - 9 * ρc)) ρc, D' x ^ 2 ≤ δ₀ :=
    hF.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε'.le _))
  set a : R3 := v + frontPoint (L / 2 - 9 * ρc) with ha
  have h0 : ∫ y in closedBall a ρc, D y ^ 2 ≤ δ₀ := by
    rw [setIntegral_closedBall_translate (fun y => D y ^ 2) a]
    rw [setIntegral_closedBall_translate (fun y => D' y ^ 2)] at hF'
    simpa [hD', ha, add_assoc] using hF'
  -- the region bounds
  have hreg0 : ∀ y : R3, |y 0 - L / 2| < w → |y 1| < L → |y 2| < L → |D y| ≤ KD :=
    fun y h1 h2 h3 => by
      have := hbd y h1 h2 h3 0 (by norm_num)
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hreg1 : ∀ y : R3, |y 0 - L / 2| < w → |y 1| < L → |y 2| < L → ‖fderiv ℝ D y‖ ≤ KD :=
    fun y h1 h2 h3 => by
      have := hbd y h1 h2 h3 1 (by norm_num)
      rwa [norm_iteratedFDeriv_one] at this
  have ha0 : a 0 = L / 2 - 9 * ρc := by simp [ha, hv, frontPoint]
  have ha1 : a 1 = q 1 := by simp [ha, hv, frontPoint]
  have ha2 : a 2 = q 2 := by simp [ha, hv, frontPoint]
  have hseg : ∀ s ∈ segment ℝ a z, |s 0 - L / 2| ≤ 9 * ρc ∧ |s 1| < L / 2 ∧ |s 2| < L / 2 := by
    intro s hs
    have e0 := coord_mem_uIcc_of_mem_segment hs 0
    rw [ha0, hz0, mem_uIcc] at e0
    refine ⟨?_, abs_lt_of_mem_uIcc (coord_mem_uIcc_of_mem_segment hs 1)
        (by rw [ha1]; linarith [abs_nonneg u]) hz1,
      abs_lt_of_mem_uIcc (coord_mem_uIcc_of_mem_segment hs 2)
        (by rw [ha2]; linarith [abs_nonneg u]) hz2⟩
    rw [abs_le]; rcases e0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  have hnear : ∀ s ∈ segment ℝ a z, ∀ y : R3, dist y s < 4 * ρc →
      |y 0 - L / 2| < w ∧ |y 1| < L ∧ |y 2| < L := by
    intro s hs y hy
    obtain ⟨e0, e1, e2⟩ := hseg s hs
    have d0 := abs_coord_le_dist y s 0
    have d1 := abs_coord_le_dist y s 1
    have d2 := abs_coord_le_dist y s 2
    have t0 := abs_sub_abs_le_abs_sub (y 0 - L / 2) (s 0 - L / 2)
    have t1 := abs_sub_abs_le_abs_sub (y 1) (s 1)
    have t2 := abs_sub_abs_le_abs_sub (y 2) (s 2)
    simp only [sub_sub_sub_cancel_right] at t0
    refine ⟨by linarith, by linarith, by linarith⟩
  set N := ssSteps L u with hN
  have hNpos : 0 < N := Nat.succ_pos _
  have hab : ‖z - a‖ ≤ N * ρc := by
    have h2L : 2 * L ≤ N * ρc := by
      have hc := Nat.le_ceil (2 * L / (u / 40))
      have : 2 * L / ρc ≤ (N : ℝ) := by
        rw [hN, ssSteps, hρc]; push_cast; linarith
      rwa [div_le_iff₀ hρc0] at this
    refine (norm_le_two_supNorm3 _).trans ?_
    have hs : supNorm3 (z - a) ≤ L := by
      unfold supNorm3
      simp only [PiLp.sub_apply, ha0, ha1, ha2, hz0]
      refine max_le ?_ (max_le ?_ ?_)
      · rw [abs_le]; constructor <;> linarith
      · have := abs_sub (z 1) (q 1); linarith [abs_nonneg u]
      · have := abs_sub (z 2) (q 2); linarith [abs_nonneg u]
    linarith
  have hM0 : 0 ≤ ssM u KD := by unfold ssM; positivity
  have hchain := segment_chain (w := D) (F := segment ℝ a z) (ρ := ρc) (M := ssM u KD)
    (δ := δ₀) hNpos hρc0 hM0 hδ₀0
    (fun s hs => ⟨D, hD, fun y hy => hΔ y (hnear s hs y hy).1, ae_of_all _ fun _ => rfl⟩)
    (fun s hs => by
      have hfin : volume (closedBall s (3 * ρc)) < ⊤ := measure_closedBall_lt_top
      have h := norm_setIntegral_le_of_norm_le_const (f := fun y => D y ^ 2) (C := KD ^ 2) hfin
        fun y hy => by
          have hy' : dist y s < 4 * ρc := lt_of_le_of_lt (mem_closedBall.1 hy) (by linarith)
          obtain ⟨n0, n1, n2⟩ := hnear s hs y hy'
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hreg0 y n0 n1 n2) 2
      rw [Measure.real, volume_closedBall_R3 s (by positivity),
        ENNReal.toReal_ofReal (by positivity)] at h
      refine (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ h).trans (le_of_eq ?_))
      unfold ssM; ring)
    subset_rfl hab h0
  -- the pointwise bound at `z`
  have hzs : z ∈ segment ℝ a z := right_mem_segment ℝ a z
  have hball : ∀ y ∈ ball z ρc, ‖fderiv ℝ D y‖ ≤ KD := fun y hy => by
    obtain ⟨n0, n1, n2⟩ := hnear z hzs y (lt_of_lt_of_le (mem_ball.1 hy) (by linarith))
    exact hreg1 y n0 n1 n2
  have := abs_le_of_local_lipschitz hD.continuous hKD hρc0
    (fun y hy => abs_sub_le_of_fderiv_le hD hball (mem_ball_self hρc0) hy) hchain
  simpa [ssT, hN] using this


/-! ## The patch tests of the output face -/

theorem patchTest_ne_zero {L w r : ℝ} (hw : 0 < w) (hr : 0 < r) {y₀ : ℝ × ℝ} {x : R3}
    (hx : patchTest L (L / 2 - w) y₀ r x ≠ 0) :
    |x 0 - L / 2| < w / 2 ∧ |x 1 - y₀.1| < r ∧ |x 2 - y₀.2| < r := by
  unfold patchTest at hx
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    refine hx ?_
    have : patchCutoff L (L / 2 - w) (x 0) = 0 := by
      unfold patchCutoff
      exact slabCutoff_eq_zero (by linarith) (by linarith)
    rw [this]; ring
  · by_contra h
    push Not at h
    refine hx ?_
    rw [SlabFacePairing3D.bumpTest_eq_zero hr h]; ring
  · by_contra h
    push Not at h
    refine hx ?_
    rw [SlabFacePairing3D.bumpTest_eq_zero hr h]; ring

theorem tsupport_patchTest_subset {L w r : ℝ} (hw : 0 < w) (hr : 0 < r) (y₀ : ℝ × ℝ) :
    tsupport (patchTest L (L / 2 - w) y₀ r) ⊆
      {x : R3 | |x 0 - L / 2| ≤ w / 2 ∧ |x 1 - y₀.1| ≤ r ∧ |x 2 - y₀.2| ≤ r} := by
  refine closure_minimal (fun x hx => ?_) ?_
  · obtain ⟨h0, h1, h2⟩ := patchTest_ne_zero hw hr hx
    exact ⟨h0.le, h1.le, h2.le⟩
  · have hc : ∀ i : Fin 3, Continuous fun x : R3 => x i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    refine (isClosed_le ((hc 0).sub continuous_const).abs continuous_const).inter
      ((isClosed_le ((hc 1).sub continuous_const).abs continuous_const).inter
        (isClosed_le ((hc 2).sub continuous_const).abs continuous_const))

theorem tsupport_patchTest_subset_nearN {L R₀ w r : ℝ} (hw : 0 < w) (hr : 0 < r)
    (hwR : w / 2 < (L / 2 - R₀) / 4) {y₀ : ℝ × ℝ} (h1 : |y₀.1| + r < L / 2)
    (h2 : |y₀.2| + r < L / 2) : tsupport (patchTest L (L / 2 - w) y₀ r) ⊆ nearN L R₀ := by
  intro x hx
  obtain ⟨e0, e1, e2⟩ := tsupport_patchTest_subset hw hr y₀ hx
  have t1 := abs_sub_abs_le_abs_sub (x 1) y₀.1
  have t2 := abs_sub_abs_le_abs_sub (x 2) y₀.2
  exact ⟨by linarith, by linarith, by linarith⟩

theorem vanishesOffPatch_patchTest {L w r rN : ℝ} (hw : 0 < w) (hwL : w < L) (hr : 0 < r)
    {V : Set R3} {q : R3} (hq0 : q 0 = L / 2) (hBV : ball q rN ⊆ V) {y₀ : ℝ × ℝ}
    (h1 : |y₀.1| + r ≤ L / 2) (h2 : |y₀.2| + r ≤ L / 2)
    (hq1 : |y₀.1 - q 1| + r ≤ rN / 2) (hq2 : |y₀.2 - q 2| + r ≤ rN / 2) :
    VanishesOffPatch L V (patchTest L (L / 2 - w) y₀ r) := by
  intro x hbox hbd hnot
  by_contra hne
  obtain ⟨e0, e1, e2⟩ := patchTest_ne_zero hw hr hne
  have t1 := abs_sub_abs_le_abs_sub (x 1) y₀.1
  have t2 := abs_sub_abs_le_abs_sub (x 2) y₀.2
  obtain ⟨i, hi⟩ := hbd
  have hx0 : x 0 = L / 2 := by
    fin_cases i
    · rcases abs_eq (by linarith : 0 ≤ L / 2) |>.1 hi with h | h
      · exact h
      · exfalso
        have h' : x 0 = -(L / 2) := h
        rw [h', abs_lt] at e0; linarith
    · exfalso; simp at hi; linarith
    · exfalso; simp at hi; linarith
  refine hnot (hBV ?_)
  rw [mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt (norm_le_two_supNorm3 _) ?_
  have s1 : |x 1 - q 1| < rN / 2 := by
    have := abs_sub_le (x 1) y₀.1 (q 1); linarith
  have s2 : |x 2 - q 2| < rN / 2 := by
    have := abs_sub_le (x 2) y₀.2 (q 2); linarith
  have hrN : 0 < rN / 2 := by linarith [abs_nonneg (y₀.1 - q 1)]
  have : supNorm3 (x - q) < rN / 2 := by
    unfold supNorm3
    simp only [PiLp.sub_apply, hx0, hq0, sub_self, abs_zero]
    exact max_lt hrN (max_lt s1 s2)
  linarith

/-! ## The exponent bookkeeping -/

theorem rate_le {KD Hc M Cf e T ρ ε : ℝ} (hKD : 0 ≤ KD) (hHc : 0 ≤ Hc) (hM : 0 ≤ M)
    (hCf : 0 < Cf) (he : 0 < e) (hT0 : 0 < T) (hρ : 0 < ρ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (8 * KD ^ 3 * ((Hc * (Cf * ε ^ (1 / 4 : ℝ)) ^ (e / 2)) ^ T * M ^ (1 - T))) ^ (1 / 5 : ℝ) +
        Real.sqrt ((Hc * (Cf * ε ^ (1 / 4 : ℝ)) ^ (e / 2)) ^ T * M ^ (1 - T) / ρ ^ 3) ≤
      ((8 * KD ^ 3 * (Hc ^ T * Cf ^ (e / 2 * T) * M ^ (1 - T))) ^ (1 / 5 : ℝ) +
        Real.sqrt (Hc ^ T * Cf ^ (e / 2 * T) * M ^ (1 - T) / ρ ^ 3)) *
        ε ^ (T * e / 40) := by
  set J := Hc ^ T * Cf ^ (e / 2 * T) * M ^ (1 - T) with hJ
  have hJ0 : 0 ≤ J := by positivity
  set φ := T * e / 8 with hφ
  have hε4 : 0 ≤ ε ^ (1 / 4 : ℝ) := Real.rpow_nonneg hε.le _
  have hI : (Hc * (Cf * ε ^ (1 / 4 : ℝ)) ^ (e / 2)) ^ T * M ^ (1 - T) = J * ε ^ φ := by
    rw [Real.mul_rpow hHc (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by positivity),
      Real.mul_rpow hCf.le hε4, ← Real.rpow_mul hε.le, hJ, hφ]
    rw [show 1 / 4 * (e / 2 * T) = T * e / 8 by ring]
    ring
  rw [hI]
  have hεφ : 0 ≤ ε ^ φ := Real.rpow_nonneg hε.le _
  have hA : (8 * KD ^ 3 * (J * ε ^ φ)) ^ (1 / 5 : ℝ) =
      (8 * KD ^ 3 * J) ^ (1 / 5 : ℝ) * ε ^ (T * e / 40) := by
    rw [← mul_assoc, Real.mul_rpow (by positivity) hεφ, ← Real.rpow_mul hε.le, hφ]
    congr 2; ring
  have hB : Real.sqrt (J * ε ^ φ / ρ ^ 3) ≤ Real.sqrt (J / ρ ^ 3) * ε ^ (T * e / 40) := by
    rw [mul_div_right_comm, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (ε ^ φ),
      ← Real.rpow_mul hε.le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
    rw [hφ]; nlinarith
  rw [hA, add_mul]
  linarith

/-! ## Bounds for the difference of the two lifts -/

/-- The lift coefficient: `4 (|A|(1 + L/2) + 3|A|(1 + 2L)) + 4 (L/2 + 1 + 2L) 3|A|`. -/
def ssKl (L A : ℝ) : ℝ :=
  4 * (|A| * (1 + L / 2) + 3 * |A| * (1 + 2 * L)) + 4 * (L / 2 + (1 + 2 * L)) * (3 * |A|)

/-- The `C²` bound of the difference of the lifts per unit `‖g‖`. -/
def ssKD (L A Bs : ℝ) : ℝ := 2 * ssKl L A * Bs + 1

theorem ssKl_nonneg {L A : ℝ} (hL : 0 < L) : 0 ≤ ssKl L A := by unfold ssKl; positivity

theorem ssKD_pos {L A Bs : ℝ} (hL : 0 < L) (hBs : 0 ≤ Bs) : 0 < ssKD L A Bs := by
  have := ssKl_nonneg (A := A) hL; unfold ssKD; positivity

theorem norm_le_two_L {L w : ℝ} {x : R3} (hL : 0 < L) (hwL : w ≤ L / 2) (h0 : |x 0 - L / 2| < w)
    (h1 : |x 1| < L) (h2 : |x 2| < L) : ‖x‖ ≤ 2 * L := by
  refine (norm_le_two_supNorm3 x).trans ?_
  have : supNorm3 x ≤ L := by
    unfold supNorm3
    refine max_le ?_ (max_le h1.le h2.le)
    have := abs_sub_abs_le_abs_sub (x 0) (L / 2)
    rw [abs_of_pos (by linarith : (0 : ℝ) < L / 2)] at this
    linarith
  linarith

open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D in
theorem normD_liftV_le_ssKl {L A α U_m : ℝ} {l : Fin 3 → ℝ} {U : R3 → ℝ} (hU : ContDiff ℝ ∞ U)
    (hL : 0 < L) (hα : |α| ≤ |A| * (1 + L / 2)) (hl : ∀ j, |l j| ≤ |A|) (hUm0 : 0 ≤ U_m)
    {x : R3} (hx : ‖x‖ ≤ 2 * L) (hUm : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i U x‖ ≤ U_m) {k : ℕ}
    (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (liftV 0 (L / 2) α l U) x‖ ≤ ssKl L A * U_m := by
  refine (normD_liftV_le (L / 2) α l hU hk x hUm).trans ?_
  have hS : ∑ j, |l j| ≤ 3 * |A| := by
    rw [Fin.sum_univ_three]; linarith [hl 0, hl 1, hl 2]
  have hS0 : 0 ≤ ∑ j, |l j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have he : ∑ j, |ek 0 j| = 1 := by simp [ek, Fin.sum_univ_three]
  have hc : |-(L / 2)| = L / 2 := by rw [abs_neg, abs_of_pos (by linarith)]
  rw [he, hc]
  have hA : 0 ≤ |A| := abs_nonneg A
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have e1 : |α| + (∑ j, |l j|) * (1 + ‖x‖) ≤ |A| * (1 + L / 2) + 3 * |A| * (1 + 2 * L) := by
    have := mul_le_mul hS (by linarith : 1 + ‖x‖ ≤ 1 + 2 * L) (by positivity) (by positivity)
    linarith
  have e2 : L / 2 + 1 * (1 + ‖x‖) ≤ L / 2 + (1 + 2 * L) := by linarith
  have e3 : 0 ≤ L / 2 + 1 * (1 + ‖x‖) := by positivity
  unfold ssKl
  have t1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 (by norm_num : (0:ℝ) ≤ 4))
    hUm0
  have t2 : 4 * (L / 2 + 1 * (1 + ‖x‖)) * ((∑ j, |l j|) * U_m) ≤
      4 * (L / 2 + (1 + 2 * L)) * (3 * |A| * U_m) := by
    refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hS hUm0) (by positivity)
      (by positivity)
  nlinarith

open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D in
theorem normD_liftDiff_le {L w A Bs G a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ} {U₁ U₂ : R3 → ℝ}
    (hL : 0 < L) (hwL : w ≤ L / 2) (hU₁ : ContDiff ℝ ∞ U₁) (hU₂ : ContDiff ℝ ∞ U₂)
    (ha₁ : |a₁| ≤ |A| * (1 + L / 2)) (ha₂ : |a₂| ≤ |A| * (1 + L / 2))
    (hl₁ : ∀ j, |l₁ j| ≤ |A|) (hl₂ : ∀ j, |l₂ j| ≤ |A|) (hBs : 0 ≤ Bs) (hG : 0 ≤ G)
    (hb₁ : ∀ x : R3, |x 0 - L / 2| < w → ∀ i ≤ 3, ‖iteratedFDeriv ℝ i U₁ x‖ ≤ Bs * G)
    (hb₂ : ∀ x : R3, |x 0 - L / 2| < w → ∀ i ≤ 3, ‖iteratedFDeriv ℝ i U₂ x‖ ≤ Bs * G)
    {x : R3} (h0 : |x 0 - L / 2| < w) (h1 : |x 1| < L) (h2 : |x 2| < L) {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (liftV 0 (L / 2) a₁ l₁ U₁ - liftV 0 (L / 2) a₂ l₂ U₂) x‖ ≤
      ssKD L A Bs * G := by
  have hx := norm_le_two_L hL hwL h0 h1 h2
  have hkk : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := by simp
  rw [iteratedFDeriv_sub_apply ((contDiff_liftV 0 _ a₁ l₁ hU₁).of_le hkk).contDiffAt
    ((contDiff_liftV 0 _ a₂ l₂ hU₂).of_le hkk).contDiffAt]
  refine (norm_sub_le _ _).trans ?_
  have t1 := normD_liftV_le_ssKl hU₁ hL ha₁ hl₁ (mul_nonneg hBs hG) hx (hb₁ x h0) hk
  have t2 := normD_liftV_le_ssKl hU₂ hL ha₂ hl₂ (mul_nonneg hBs hG) hx (hb₂ x h0) hk
  have := ssKl_nonneg (A := A) hL
  unfold ssKD
  nlinarith [mul_nonneg hBs hG]

/-! ## From weak face data at the patch to every point of the open face -/

/-- The unit of the face geometry: `min ((L/2 - R₀)/4) r_N / 8`. -/
def ssU (L R₀ rN : ℝ) : ℝ := min ((L / 2 - R₀) / 4) rN / 8

/-- The face-data rate per unit `ε^{1/4}`. -/
def ssCf (L R₀ rN KD : ℝ) : ℝ :=
  patchBoundConst L (L / 2 - (L / 2 - R₀) / 4) (ssU L R₀ rN) * (ssU L R₀ rN)⁻¹ ^ 3 +
    2 * ssU L R₀ rN * KD + 1

/-- The final Hölder exponent `θ = t θ₀ / 40`. -/
def ssθ (L R₀ rN : ℝ) : ℝ := ssT L (ssU L R₀ rN) * ssExp (ssU L R₀ rN) / 40

/-- The `ε`-free factor of the chained mass. -/
def ssJ (L R₀ rN KD : ℝ) : ℝ :=
  ssHc (ssU L R₀ rN) KD ^ ssT L (ssU L R₀ rN) *
    ssCf L R₀ rN KD ^ (ssExp (ssU L R₀ rN) / 2 * ssT L (ssU L R₀ rN)) *
      ssM (ssU L R₀ rN) KD ^ (1 - ssT L (ssU L R₀ rN))

/-- The constant for small `ε`. -/
def ssQ (L R₀ rN KD : ℝ) : ℝ :=
  (8 * KD ^ 3 * ssJ L R₀ rN KD) ^ (1 / 5 : ℝ) +
    Real.sqrt (ssJ L R₀ rN KD / (ssU L R₀ rN / 40) ^ 3)

/-- Below this `ε` the face data is small enough for the half-ball estimate. -/
def ssEps (L R₀ rN KD : ℝ) : ℝ := (ssSmall (ssU L R₀ rN) KD / ssCf L R₀ rN KD) ^ 4

/-- The final constant. -/
def ssK (L R₀ rN KD : ℝ) : ℝ :=
  ssQ L R₀ rN KD + KD * ssEps L R₀ rN KD ^ (-ssθ L R₀ rN)

theorem ssU_pos {L R₀ rN : ℝ} (hR₀L : R₀ < L / 2) (hrN : 0 < rN) : 0 < ssU L R₀ rN := by
  unfold ssU; have := lt_min (by linarith : 0 < (L / 2 - R₀) / 4) hrN; positivity

theorem ssSmall_pos {u KD : ℝ} (hu : 0 < u) (hKD : 0 ≤ KD) : 0 < ssSmall u KD := by
  unfold ssSmall
  have hcap : 0 ≤ capConst 2 (u / 8) (KD * (3 * u / 4 + 1))
      (volume.real (closedBall (frontCentre (u / 8)) (u / 2))) := by
    unfold capConst
    have : 0 ≤ volume.real (closedBall (frontCentre (u / 8)) (u / 2)) := measureReal_nonneg
    positivity
  exact lt_min one_pos (pow_pos (lt_min (by positivity) (by positivity)) 2)

theorem ssExp_pos {u : ℝ} (hu : 0 < u) : 0 < ssExp u :=
  (threeBallExponent_mem (by positivity) (by linarith) (by linarith)).1

theorem ssT_pos (L u : ℝ) : 0 < ssT L u := pow_pos chainExponent_mem.1 _

theorem ssθ_pos {L R₀ rN : ℝ} (hR₀L : R₀ < L / 2) (hrN : 0 < rN) : 0 < ssθ L R₀ rN := by
  have := ssExp_pos (ssU_pos hR₀L hrN)
  have := ssT_pos L (ssU L R₀ rN)
  unfold ssθ; positivity

theorem ssCf_pos {L R₀ rN KD : ℝ} (hR₀L : R₀ < L / 2) (hrN : 0 < rN) (hKD : 0 ≤ KD) :
    0 < ssCf L R₀ rN KD := by
  have hu := ssU_pos hR₀L hrN
  have : 0 ≤ patchBoundConst L (L / 2 - (L / 2 - R₀) / 4) (ssU L R₀ rN) := Real.sqrt_nonneg _
  unfold ssCf; positivity

theorem ssK_pos {L R₀ rN KD : ℝ} (hR₀L : R₀ < L / 2) (hrN : 0 < rN) (hKD : 0 < KD) :
    0 < ssK L R₀ rN KD := by
  have hu := ssU_pos hR₀L hrN
  have hE : 0 < ssEps L R₀ rN KD := by
    unfold ssEps
    exact pow_pos (div_pos (ssSmall_pos hu hKD.le) (ssCf_pos hR₀L hrN hKD.le)) 4
  have hQ : 0 ≤ ssQ L R₀ rN KD := by
    unfold ssQ
    exact add_nonneg (Real.rpow_nonneg (by
      have : 0 ≤ ssJ L R₀ rN KD := by
        unfold ssJ
        have h1 : 0 ≤ ssHc (ssU L R₀ rN) KD := le_max_right _ _
        have h2 := (ssCf_pos hR₀L hrN hKD.le).le
        have h3 : 0 ≤ ssM (ssU L R₀ rN) KD := by unfold ssM; positivity
        positivity
      positivity) _) (Real.sqrt_nonneg _)
  unfold ssK
  have := Real.rpow_pos_of_pos hE (-ssθ L R₀ rN)
  positivity

/-- The face-data rate: `ε · patchTestConst(u ε^{1/4}) + 2 (u ε^{1/4}) KD ≤ Cf ε^{1/4}`. -/
theorem patch_rate_le_ssCf {L R₀ rN KD ε : ℝ} (hL : 0 < L) (hR₀L : R₀ < L / 2) (hrN : 0 < rN)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ε * patchTestConst L (L / 2 - (L / 2 - R₀) / 4) (ssU L R₀ rN * ε ^ (1 / 4 : ℝ)) +
        2 * (ssU L R₀ rN * ε ^ (1 / 4 : ℝ)) * KD ≤ ssCf L R₀ rN KD * ε ^ (1 / 4 : ℝ) := by
  have hu := ssU_pos hR₀L hrN
  set u := ssU L R₀ rN with hu_def'
  set t := ε ^ (1 / 4 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hε _
  have ht1 : t ≤ 1 := Real.rpow_le_one hε.le hε1 (by norm_num)
  have ht4 : t ^ 4 = ε := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
  have hr : 0 < u * t := mul_pos hu ht0
  have hru : u * t ≤ u := by nlinarith
  have hP := patchTestConst_le (R₀ := L / 2 - (L / 2 - R₀) / 4) hL hr hru
  set P := patchBoundConst L (L / 2 - (L / 2 - R₀) / 4) u
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have e : ε * (P * (u * t)⁻¹ ^ 3) = P * u⁻¹ ^ 3 * t := by
    rw [← ht4, mul_inv, mul_pow]
    field_simp
  have h1 : ε * patchTestConst L (L / 2 - (L / 2 - R₀) / 4) (u * t) ≤ P * u⁻¹ ^ 3 * t := by
    rw [← e]; exact mul_le_mul_of_nonneg_left hP hε.le
  unfold ssCf
  rw [← hu_def']
  nlinarith

theorem integrableOn_boxCube_face {L : ℝ} {F : R3 → ℝ} (hF : Continuous F) :
    IntegrableOn (fun y => F (boxPoint b3 0 (L / 2) y)) (boxCube 2 L) := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin 2 => Icc (-L / 2) (L / 2)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine ((hF.comp (continuous_boxPoint b3 0 (L / 2))).continuousOn.integrableOn_compact
      hK).mono_set ?_
  intro y hy
  simp only [boxCube, mem_univ_pi, mem_Ioc] at hy
  simp only [mem_univ_pi, mem_Icc]
  exact fun i => ⟨(hy i).1.le, (hy i).2⟩

set_option maxHeartbeats 400000 in
-- The proof is one long chain of `have`s over many `set` abbreviations; elaborating it needs
-- about twice the default heartbeat budget.
/-- **Face continuation for one function.** `D` is harmonic on the slab
`|x₀ - L/2| < (L/2 - R₀)/4`, `C²`-bounded by `KD · G` on its part with `|x₁|, |x₂| < L`, has
`∂₀ D = 0` on the plane, and its face integrals against the smooth tests living in `nearN`
and on the patch `V_N` are at most `ε G ‖h‖_{H¹}`. Then `|D| ≤ ssK · ε^θ · G` on the whole
open face. -/
theorem abs_le_on_face {D : R3 → ℝ} (hD : ContDiff ℝ ∞ D) {L R₀ rN KD G ε : ℝ} {qN : R3}
    {V_N : Set R3} (hL : 0 < L) (hR₀ : 0 ≤ R₀) (hR₀L : R₀ < L / 2) (hrN : 0 < rN)
    (hq0 : qN 0 = L / 2) (hq1 : |qN 1| + rN < L / 2) (hq2 : |qN 2| + rN < L / 2)
    (hBN : ball qN rN ⊆ V_N)
    (hΔ : ∀ x : R3, |x 0 - L / 2| < (L / 2 - R₀) / 4 → Δ D x = 0)
    (hbd : ∀ x : R3, |x 0 - L / 2| < (L / 2 - R₀) / 4 → |x 1| < L → |x 2| < L → ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k D x‖ ≤ KD * G)
    (hKD : 0 < KD) (hG : 0 ≤ G)
    (hpd : ∀ x : R3, x 0 = L / 2 → fderiv ℝ D x (EuclideanSpace.single 0 1) = 0)
    (hP : ∀ (h : R3 → ℝ) (hh : ContDiff ℝ ∞ h), tsupport h ⊆ nearN L R₀ →
      VanishesOffPatch L V_N h →
      |∫ y in boxCube 2 L, h (boxPoint b3 0 (L / 2) y) * D (boxPoint b3 0 (L / 2) y)| ≤
        ε * G * boxNorm L (embH1 L hL h (contDiff_one_of_top hh)))
    (hε : 0 < ε) (hε1 : ε ≤ 1) {z : R3} (hz0 : z 0 = L / 2) (hz1 : |z 1| < L / 2)
    (hz2 : |z 2| < L / 2) :
    |D z| ≤ ssK L R₀ rN KD * ε ^ ssθ L R₀ rN * G := by
  set w := (L / 2 - R₀) / 4 with hw
  have hw0 : 0 < w := by rw [hw]; linarith
  have hwL : w ≤ L / 8 := by rw [hw]; linarith
  set u := ssU L R₀ rN with hu_def
  have hu : 0 < u := ssU_pos hR₀L hrN
  have huw : 8 * u ≤ w := by
    rw [hu_def, ssU]; have := min_le_left ((L / 2 - R₀) / 4) rN; linarith
  have hur : 8 * u ≤ rN := by
    rw [hu_def, ssU]; have := min_le_right ((L / 2 - R₀) / 4) rN; linarith
  have hzreg : |z 0 - L / 2| < w ∧ |z 1| < L ∧ |z 2| < L :=
    ⟨by rw [hz0, sub_self, abs_zero]; exact hw0, by linarith, by linarith⟩
  have hK0 : 0 < ssK L R₀ rN KD := ssK_pos hR₀L hrN hKD
  have hθ0 : 0 < ssθ L R₀ rN := ssθ_pos hR₀L hrN
  have hεθ : 0 < ε ^ ssθ L R₀ rN := Real.rpow_pos_of_pos hε _
  rcases hG.eq_or_lt with hG0 | hGpos
  · have := hbd z hzreg.1 hzreg.2.1 hzreg.2.2 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, ← hG0, mul_zero] at this
    rw [← hG0, mul_zero]; exact this
  -- normalise
  set Dn : R3 → ℝ := G⁻¹ • D with hDn
  have hDnc : ContDiff ℝ ∞ Dn := hD.const_smul G⁻¹
  have hDd : Differentiable ℝ D := hD.differentiable (by simp)
  have hDnbd : ∀ x : R3, |x 0 - L / 2| < w → |x 1| < L → |x 2| < L → ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k Dn x‖ ≤ KD := fun x h0 h1 h2 k hk => by
    rw [hDn, iteratedFDeriv_const_smul_apply ((hD.of_le (by simp)).contDiffAt), norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hGpos, inv_mul_le_iff₀ hGpos, mul_comm G KD]
    exact hbd x h0 h1 h2 k hk
  have hDnΔ : ∀ x : R3, |x 0 - L / 2| < w → Δ Dn x = 0 := fun x hx => by
    rw [hDn, _root_.InnerProductSpace.laplacian_smul _ ((hD.of_le (by simp)).contDiffAt),
      hΔ x hx, smul_zero]
  have hDnpd : ∀ x : R3, x 0 = L / 2 → fderiv ℝ Dn x (EuclideanSpace.single 0 1) = 0 :=
    fun x hx => by
      rw [hDn, fderiv_const_smul (hDd x)]
      simp [hpd x hx]
  -- the face data
  set t := ε ^ (1 / 4 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hε _
  have ht1 : t ≤ 1 := Real.rpow_le_one hε.le hε1 (by norm_num)
  set r := u * t with hr_def
  have hr : 0 < r := mul_pos hu ht0
  have hru : r ≤ u := by rw [hr_def]; nlinarith
  set ε' := ssCf L R₀ rN KD * t with hε'_def
  have hε'0 : 0 < ε' := mul_pos (ssCf_pos hR₀L hrN hKD.le) ht0
  have hface : ∀ y : ℝ × ℝ, |y.1 - qN 1| ≤ 3 * u / 4 → |y.2 - qN 2| ≤ 3 * u / 4 →
      |Dn (faceAt L y)| ≤ ε' := by
    intro y₀ h1 h2
    have a1 := abs_sub_abs_le_abs_sub y₀.1 (qN 1)
    have a2 := abs_sub_abs_le_abs_sub y₀.2 (qN 2)
    have hy1 : |y₀.1| + r < L / 2 := by linarith
    have hy2 : |y₀.2| + r < L / 2 := by linarith
    set h := patchTest L (L / 2 - w) y₀ r with hh_def
    have hhc : ContDiff ℝ ∞ h := contDiff_patchTest L (L / 2 - w) y₀ r
    have hts : tsupport h ⊆ nearN L R₀ :=
      tsupport_patchTest_subset_nearN hw0 hr (by rw [hw]; linarith) hy1 hy2
    have hvan : VanishesOffPatch L V_N h :=
      vanishesOffPatch_patchTest hw0 (by linarith) hr hq0 hBN hy1.le hy2.le
        (by linarith) (by linarith)
    have hPh := hP h hhc hts hvan
    have hnorm : boxNorm L (embH1 L hL h (contDiff_one_of_top hhc)) ≤
        patchTestConst L (L / 2 - w) r :=
      norm_patchTest_le hL (by linarith) y₀ hr
    have hη : |∫ y in boxCube 2 L, patchTest L (L / 2 - w) y₀ r (boxPoint b3 0 (L / 2) y) *
        D (boxPoint b3 0 (L / 2) y)| ≤ ε * G * patchTestConst L (L / 2 - w) r :=
      hPh.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
    -- the slope of `D` on the face square
    have hball : ∀ x ∈ ball (faceAt L y₀) (3 * r), ‖fderiv ℝ D x‖ ≤ KD * G := fun x hx => by
      have d0 := abs_coord_le_dist x (faceAt L y₀) 0
      have d1 := abs_coord_le_dist x (faceAt L y₀) 1
      have d2 := abs_coord_le_dist x (faceAt L y₀) 2
      have f0 : faceAt L y₀ 0 = L / 2 := by simp [faceAt]
      have f1 : faceAt L y₀ 1 = y₀.1 := by simp [faceAt]
      have f2 : faceAt L y₀ 2 = y₀.2 := by simp [faceAt]
      rw [f0] at d0; rw [f1] at d1; rw [f2] at d2
      have hx' := mem_ball.1 hx
      have b1 := abs_sub_abs_le_abs_sub (x 1) y₀.1
      have b2 := abs_sub_abs_le_abs_sub (x 2) y₀.2
      have := hbd x (by linarith) (by linarith) (by linarith) 1 (by norm_num)
      rwa [norm_iteratedFDeriv_one] at this
    have hLip : ∀ y : ℝ × ℝ, |y.1 - y₀.1| ≤ r → |y.2 - y₀.2| ≤ r →
        |D (faceAt L y) - D (faceAt L y₀)| ≤ KD * G * (2 * r) := fun y e1 e2 => by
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
      exact this.trans (mul_le_mul_of_nonneg_left hd (by positivity))
    have hf := abs_face_le_of_patch hD.continuous (by linarith : L / 2 - w < L / 2) hr
      (by have := (abs_lt.1 (show |y₀.1| < L / 2 - r by linarith)).1; linarith)
      (by have := (abs_lt.1 (show |y₀.1| < L / 2 - r by linarith)).2; linarith)
      (by have := (abs_lt.1 (show |y₀.2| < L / 2 - r by linarith)).1; linarith)
      (by have := (abs_lt.1 (show |y₀.2| < L / 2 - r by linarith)).2; linarith) hLip hη
    have hrate := patch_rate_le_ssCf (KD := KD) hL hR₀L hrN hε hε1
    rw [← hu_def, ← ht, ← hr_def, ← hw] at hrate
    rw [hDn, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hGpos,
      inv_mul_le_iff₀ hGpos]
    calc |D (faceAt L y₀)| ≤ ε * G * patchTestConst L (L / 2 - w) r + KD * G * (2 * r) := hf
      _ = G * (ε * patchTestConst L (L / 2 - w) r + 2 * r * KD) := by ring
      _ ≤ G * ε' := mul_le_mul_of_nonneg_left hrate hGpos.le
  -- small or large data
  have hzbound : |Dn z| ≤ ssK L R₀ rN KD * ε ^ ssθ L R₀ rN := by
    by_cases hsm : ε' ≤ ssSmall u KD
    · have hcore := abs_le_of_face_square hDnc hL hu huw (by linarith) (by linarith)
        (by linarith) hDnΔ hDnbd hKD hDnpd hface hε'0 hsm hz0 hz1 hz2
      have hrate := rate_le hKD.le (le_max_right _ _) (by unfold ssM; positivity)
        (ssCf_pos hR₀L hrN hKD.le) (ssExp_pos hu) (ssT_pos L u) (by positivity : 0 < u / 40)
        hε hε1 (Hc := ssHc u KD) (M := ssM u KD) (Cf := ssCf L R₀ rN KD)
      rw [← ht] at hrate
      have hQ : ssQ L R₀ rN KD * ε ^ ssθ L R₀ rN ≤ ssK L R₀ rN KD * ε ^ ssθ L R₀ rN := by
        refine mul_le_mul_of_nonneg_right ?_ hεθ.le
        unfold ssK
        have hE : 0 < ssEps L R₀ rN KD := by
          unfold ssEps
          exact pow_pos (div_pos (ssSmall_pos hu hKD.le) (ssCf_pos hR₀L hrN hKD.le)) 4
        have := Real.rpow_pos_of_pos hE (-ssθ L R₀ rN)
        nlinarith
      refine hcore.trans (hrate.trans (le_trans (le_of_eq ?_) hQ))
      unfold ssQ ssJ ssθ
      rw [← hu_def]
    · push Not at hsm
      have hs0 := ssSmall_pos hu hKD.le
      have hCf := ssCf_pos hR₀L hrN hKD.le
      have hE : 0 < ssEps L R₀ rN KD := by
        unfold ssEps; exact pow_pos (div_pos hs0 hCf) 4
      have hεE : ssEps L R₀ rN KD ≤ ε := by
        have h1 : ssSmall u KD / ssCf L R₀ rN KD ≤ t := by
          rw [div_le_iff₀ hCf]; rw [hε'_def] at hsm; linarith
        have h2 := pow_le_pow_left₀ (div_pos hs0 hCf).le h1 4
        have ht4 : t ^ 4 = ε := by
          rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
        unfold ssEps; rw [← hu_def]; linarith
      have h1 : 1 ≤ ssEps L R₀ rN KD ^ (-ssθ L R₀ rN) * ε ^ ssθ L R₀ rN := by
        rw [Real.rpow_neg hE.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hE _),
          one_mul]
        exact Real.rpow_le_rpow hE.le hεE hθ0.le
      have hb := hDnbd z hzreg.1 hzreg.2.1 hzreg.2.2 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hb
      have hQ0 : 0 ≤ ssQ L R₀ rN KD * ε ^ ssθ L R₀ rN := by
        have := hK0; unfold ssK at this
        have hQ' : 0 ≤ ssQ L R₀ rN KD := by
          unfold ssQ
          refine add_nonneg (Real.rpow_nonneg ?_ _) (Real.sqrt_nonneg _)
          have : 0 ≤ ssJ L R₀ rN KD := by
            unfold ssJ
            have h1 : 0 ≤ ssHc (ssU L R₀ rN) KD := le_max_right _ _
            have h3 : 0 ≤ ssM (ssU L R₀ rN) KD := by unfold ssM; positivity
            positivity
          positivity
        positivity
      calc |Dn z| ≤ KD := hb
        _ ≤ KD * (ssEps L R₀ rN KD ^ (-ssθ L R₀ rN) * ε ^ ssθ L R₀ rN) :=
            le_mul_of_one_le_right hKD.le h1
        _ ≤ ssK L R₀ rN KD * ε ^ ssθ L R₀ rN := by unfold ssK; nlinarith
  have hDz : D z = G * Dn z := by
    rw [hDn, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hGpos.ne', one_mul]
  rw [hDz, abs_mul, abs_of_pos hGpos]
  nlinarith

open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D in
/-- **Rung SS3: the quantitative first face continuation.** The DtN gap on the output patch moves
to every output test supported near the whole open face `F_N`, with a Hölder loss `K ε^θ`
uniform in the test (constants before the conductivities), for inputs `g` vanishing on
`∂Q ∩ {x₀ > R₀}`. -/
theorem exists_faceGap_le {L σ m A c C R₀ : ℝ} (hL : 0 < L) (hc : 0 < c) (hm : 0 < m)
    (hσR : σ ≤ R₀) (hR₀ : 0 ≤ R₀) (hR₀L : R₀ < L / 2)
    {V_D V_N : Set R3} {qN : R3} {rN : ℝ} (hrN : 0 < rN) (hq0 : qN 0 = L / 2)
    (hq1 : |qN 1| + rN < L / 2) (hq2 : |qN 2| + rN < L / 2) (hBN : ball qN rN ⊆ V_N) :
    ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧
      ∀ (γ₁ γ₂ s₁ s₂ : R3 → ℝ) (a₁ a₂ : ℝ) (l₁ l₂ : Fin 3 → ℝ),
        AffineLayer L σ m A γ₁ s₁ a₁ l₁ → AffineLayer L σ m A γ₂ s₂ a₂ l₂ →
        ∀ (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
          (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) (ε : ℝ),
          0 < ε → ε ≤ 1 →
          LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
            (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N ε →
          ∀ (g : R3 → ℝ) (hg : ContDiff ℝ ∞ g), VanishesOffPatch L V_D g →
            (∀ x, IsBoxBdryPoint L x → R₀ < x 0 → g x = 0) →
          ∀ (H : R3 → ℝ) (hH : ContDiff ℝ ∞ H), tsupport H ⊆ nearN L R₀ →
            |weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
                (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH)) -
              weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
                (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH))| ≤
              K * ε ^ θ * boxNorm L (embH1 L hL g (contDiff_one_of_top hg)) *
                ∫ y in boxCube 2 L, |H (boxPoint b3 0 (L / 2) y)| := by
  have hR₁L : (R₀ + L / 2) / 2 < L / 2 := by linarith
  set w := (L / 2 - R₀) / 4 with hw
  have hw0 : 0 < w := by rw [hw]; linarith
  set B : ℕ → ℝ := fun k => slabCoeffConst L ((R₀ + L / 2) / 2) * (A * liftValConst L c C) *
    slabSupConst L ((L / 2 - R₀) / 2) k with hB
  set Bs := |B 0| + |B 1| + |B 2| + |B 3| with hBs
  have hBs0 : 0 ≤ Bs := by positivity
  set KD := ssKD L A Bs with hKD
  have hKD0 : 0 < KD := ssKD_pos hL hBs0
  refine ⟨ssK L R₀ rN KD, ssθ L R₀ rN, ssK_pos hR₀L hrN hKD0, ssθ_pos hR₀L hrN, ?_⟩
  intro γ₁ γ₂ s₁ s₂ a₁ a₂ l₁ l₂ h₁ h₂ hγ₁ hγ₂ hb₁ hb₂ ε hε hε1 hclose g hg hgV hg0 H hH hHs
  obtain ⟨U₁, hU₁, hΔ₁, hbd₁, hz₁, hcur₁⟩ :=
    exists_slab_current hL hc hm h₁ hγ₁ hb₁ hσR hR₀ hR₀L hg hg0
  obtain ⟨U₂, hU₂, hΔ₂, hbd₂, hz₂, hcur₂⟩ :=
    exists_slab_current hL hc hm h₂ hγ₂ hb₂ hσR hR₀ hR₀L hg hg0
  set G := boxNorm L (embH1 L hL g (contDiff_one_of_top hg)) with hG
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hUb : ∀ U : R3 → ℝ, (∀ (k : ℕ) (x : R3), |x 0 - L / 2| < w →
      ‖iteratedFDeriv ℝ k U x‖ ≤ slabCoeffConst L ((R₀ + L / 2) / 2) *
        (A * (liftValConst L c C * G)) * slabSupConst L ((L / 2 - R₀) / 2) k) →
      ∀ x : R3, |x 0 - L / 2| < w → ∀ i ≤ 3, ‖iteratedFDeriv ℝ i U x‖ ≤ Bs * G := by
    intro U hU x hx i hi
    have e : slabCoeffConst L ((R₀ + L / 2) / 2) * (A * (liftValConst L c C * G)) *
        slabSupConst L ((L / 2 - R₀) / 2) i = B i * G := by simp only [hB]; ring
    refine ((hU i x hx).trans (le_of_eq e)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hG0
    have h0 := abs_nonneg (B 0); have h1 := abs_nonneg (B 1)
    have h2 := abs_nonneg (B 2); have h3 := abs_nonneg (B 3)
    interval_cases i
    · linarith [le_abs_self (B 0)]
    · linarith [le_abs_self (B 1)]
    · linarith [le_abs_self (B 2)]
    · linarith [le_abs_self (B 3)]
  have hσL : σ ≤ L / 2 := by linarith
  have hcoef : ∀ {γ s : R3 → ℝ} {a : ℝ} {l : Fin 3 → ℝ}, AffineLayer L σ m A γ s a l →
      |a| ≤ |A| * (1 + L / 2) ∧ ∀ j, |l j| ≤ |A| := by
    intro γ s a l h
    have hA0 : 0 ≤ A := hm.le.trans ((h.bnd 0).1.trans (h.bnd 0).2)
    have hf := abs_affine_face_le hL hm h hσL 0
    have hl0 := h.slope 0
    refine ⟨?_, fun j => (h.slope j).trans (le_abs_self A)⟩
    have : |a| ≤ |a + l 0 * (L / 2)| + |l 0| * (L / 2) := by
      have := abs_sub (a + l 0 * (L / 2)) (l 0 * (L / 2))
      rw [add_sub_cancel_right, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < L / 2)] at this
      exact this
    rw [abs_of_nonneg hA0]
    nlinarith
  obtain ⟨ha₁, hl₁⟩ := hcoef h₁
  obtain ⟨ha₂, hl₂⟩ := hcoef h₂
  set D : R3 → ℝ := liftV 0 (L / 2) a₁ l₁ U₁ - liftV 0 (L / 2) a₂ l₂ U₂ with hD
  have hDc : ContDiff ℝ ∞ D := (contDiff_liftV 0 _ a₁ l₁ hU₁).sub (contDiff_liftV 0 _ a₂ l₂ hU₂)
  have hslab : IsOpen {x : R3 | |x 0 - L / 2| < w} :=
    isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.sub
      continuous_const).abs) continuous_const
  have hDΔ : ∀ x : R3, |x 0 - L / 2| < w → Δ D x = 0 := fun x hx => by
    rw [hD, ContDiffAt.laplacian_sub
      ((contDiff_liftV 0 _ a₁ l₁ hU₁).of_le (by simp)).contDiffAt
      ((contDiff_liftV 0 _ a₂ l₂ hU₂).of_le (by simp)).contDiffAt,
      laplacian_liftV_eq_zero 0 _ a₁ l₁ hU₁ hslab (fun y hy => hΔ₁ y hy) hx,
      laplacian_liftV_eq_zero 0 _ a₂ l₂ hU₂ hslab (fun y hy => hΔ₂ y hy) hx, sub_zero]
  have hDbd : ∀ x : R3, |x 0 - L / 2| < w → |x 1| < L → |x 2| < L → ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k D x‖ ≤ KD * G := fun x h0 h1 h2 k hk =>
    normD_liftDiff_le hL (by rw [hw]; linarith) hU₁ hU₂ ha₁ ha₂ hl₁ hl₂ hBs0 hG0
      (hUb U₁ hbd₁) (hUb U₂ hbd₂) h0 h1 h2 hk
  have hDpd : ∀ x : R3, x 0 = L / 2 → fderiv ℝ D x (EuclideanSpace.single 0 1) = 0 := by
    intro x hx
    have hxs : x ∈ {x : R3 | |x 0 - L / 2| < w} := by
      simp only [mem_ofPred_eq]; rw [hx, sub_self, abs_zero]; exact hw0
    have d1 := ((contDiff_liftV 0 (L / 2) a₁ l₁ hU₁).differentiable (by simp)) x
    have d2 := ((contDiff_liftV 0 (L / 2) a₂ l₂ hU₂).differentiable (by simp)) x
    rw [hD, fderiv_sub d1 d2, sub_apply]
    have p1 := pd_liftV_of_plane 0 (L / 2) a₁ l₁ hU₁ hslab (fun y _ hy => hz₁ y hy)
      (fun y hy => hΔ₁ y hy) hxs hx
    have p2 := pd_liftV_of_plane 0 (L / 2) a₂ l₂ hU₂ hslab (fun y _ hy => hz₂ y hy)
      (fun y hy => hΔ₂ y hy) hxs hx
    change pdN _ 0 x - pdN _ 0 x = 0
    rw [p1, p2, sub_zero]
  have hbp0 : ∀ y : Fin 2 → ℝ, boxPoint b3 0 (L / 2) y 0 = L / 2 := fun y => by
    rw [boxPoint_b3_coord]; simp
  have hcur : ∀ (H' : R3 → ℝ) (hH' : ContDiff ℝ ∞ H'), tsupport H' ⊆ nearN L R₀ →
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
          (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H' (contDiff_one_of_top hH')) -
        weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
          (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H' (contDiff_one_of_top hH')) =
        ∫ y in boxCube 2 L, H' (boxPoint b3 0 (L / 2) y) * D (boxPoint b3 0 (L / 2) y) := by
    intro H' hH' hts
    rw [hcur₁ H' hH' hts, hcur₂ H' hH' hts, ← integral_sub]
    · refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
      simp only [hD, Pi.sub_apply, liftV_of_plane (hbp0 y)]
      simp only [OppositeFaceAffineLayerGauge3D.affineFn,
        MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D.aff]
      ring
    · exact integrableOn_boxCube_face (hH'.continuous.mul
        (((contDiff_aff a₁ l₁).mul (contDiff_pd_top hU₁ 0)).continuous))
    · exact integrableOn_boxCube_face (hH'.continuous.mul
        (((contDiff_aff a₂ l₂).mul (contDiff_pd_top hU₂ 0)).continuous))
  have hP : ∀ (h : R3 → ℝ) (hh : ContDiff ℝ ∞ h), tsupport h ⊆ nearN L R₀ →
      VanishesOffPatch L V_N h →
      |∫ y in boxCube 2 L, h (boxPoint b3 0 (L / 2) y) * D (boxPoint b3 0 (L / 2) y)| ≤
        ε * G * boxNorm L (embH1 L hL h (contDiff_one_of_top hh)) := fun h hh hts hvan => by
    rw [← hcur h hh hts]
    exact hclose g h hg hh hgV hvan
  have hface : ∀ z : R3, z 0 = L / 2 → |z 1| < L / 2 → |z 2| < L / 2 →
      |D z| ≤ ssK L R₀ rN KD * ε ^ ssθ L R₀ rN * G := fun z hz0 hz1 hz2 =>
    abs_le_on_face hDc hL hR₀ hR₀L hrN hq0 hq1 hq2 hBN hDΔ hDbd hKD0 hG0 hDpd hP hε hε1
      hz0 hz1 hz2
  rw [hcur H hH hHs]
  set Kε := ssK L R₀ rN KD * ε ^ ssθ L R₀ rN * G with hKε
  have hKε0 : 0 ≤ Kε := by
    have := ssK_pos hR₀L hrN hKD0
    have := Real.rpow_pos_of_pos hε (ssθ L R₀ rN)
    positivity
  have hint1 : IntegrableOn (fun y => |H (boxPoint b3 0 (L / 2) y) *
      D (boxPoint b3 0 (L / 2) y)|) (boxCube 2 L) :=
    integrableOn_boxCube_face (F := fun x => |H x * D x|) (hH.continuous.mul hDc.continuous).abs
  have hint2 : IntegrableOn (fun y => |H (boxPoint b3 0 (L / 2) y)| * Kε) (boxCube 2 L) :=
    integrableOn_boxCube_face (F := fun x => |H x| * Kε) (hH.continuous.abs.mul continuous_const)
  calc |∫ y in boxCube 2 L, H (boxPoint b3 0 (L / 2) y) * D (boxPoint b3 0 (L / 2) y)|
      ≤ ∫ y in boxCube 2 L, |H (boxPoint b3 0 (L / 2) y) * D (boxPoint b3 0 (L / 2) y)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y in boxCube 2 L, |H (boxPoint b3 0 (L / 2) y)| * Kε := by
        refine setIntegral_mono_on hint1 hint2 (measurableSet_boxCube 2 L) fun y _ => ?_
        rw [abs_mul]
        by_cases hy : H (boxPoint b3 0 (L / 2) y) = 0
        · rw [hy]; simp
        · have hn := hHs (subset_tsupport _ hy)
          obtain ⟨-, n1, n2⟩ := hn
          exact mul_le_mul_of_nonneg_left (hface _ (hbp0 y) n1 n2) (abs_nonneg _)
    _ = ssK L R₀ rN KD * ε ^ ssθ L R₀ rN * G *
          ∫ y in boxCube 2 L, |H (boxPoint b3 0 (L / 2) y)| := by
        rw [integral_mul_const, hKε]; ring

end MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D
