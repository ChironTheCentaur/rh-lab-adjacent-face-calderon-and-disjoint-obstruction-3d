/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D

/-!
# Two separate tiny patches and a layer of unknown conductivity (AH106a, fifth rung)

The third rung allows two separate patches but needs the conductivity to be known (`= 1`) in a
layer along the boundary of the box. The fourth allows a layer of unknown constant conductivity
but needs the patches to share a boundary point. Here both restrictions are gone.

## Results

* `layer_constant_abs_sub_le`: two continuous conductivities, equal to constants `a₁`, `a₂` off
  `B̄(0, R)`, `2R < L`, whose data on the patches `V_D` (input) and `V_N` (output) are `ε`-close,
  satisfy `|a₁ - a₂| ≤ K ε^τ`. The patches are any two open sets that meet the boundary of the box.
* `disjoint_unknown_layer_log_stability_3D`: for the class `UnknownLayerClass` of the fourth rung,
  `|γ₁ x - γ₂ x| ≤ K (log (1/ε))^{-2κ/5}` at every point `x`, `κ = 2α/(2α+3)`, with the same
  freedom in the patches. The exponent is that of the third and fourth rungs.
* `disjoint_unknown_layer_eq_3D`: exact data give `γ₁ = γ₂`, layer included.

## Route

Fix one input `G` on `V_D`, with solutions `u₁`, `u₂`, and let `v = a₁ u₁ - a₂ u₂` (`fluxDiff`). In
the layer `v` is harmonic, its boundary values are `(a₁ - a₂) G`, and its flux through `V_N` is the
difference of the data.

1. *Small functionals have small sources* (`exists_source`). A functional on the test functions of
   a ball that is bounded by `η ‖Δφ‖` is `φ ↦ ∫ z Δφ` with `‖z‖ ≤ η` (Hahn-Banach and Riesz).
2. *Crossing the patch* (`crossing`). Near `V_N`, extended by zero outside the box, `v` is a
   harmonic function minus such a `z`. It vanishes outside the box, so the three-ball inequality
   makes it small in a ball inside. No regularity of `v` up to the boundary is needed, and the
   patch may touch an edge or a corner of the box.
3. *Through the layer* (`frame_small`): chains of balls carry the smallness to a whole frame.
4. *Reading off the jump* (`jump_mul_probe_le`). Compare `v` with `H`, the difference of the two
   solutions with input `G` for the conductivities `1` and `probeCond σ`, which equals `1` in the
   layer. Green's formula in the layer gives `(a₁ - a₂) · probeGap` as an integral over the frame,
   which is small. `G` and `σ` can be chosen once and for all with `probeGap ≠ 0`
   (`exists_probe`).
5. Dividing each conductivity by its layer constant reduces to the third rung with data
   `O(ε^τ)`-close, which changes the constant but not the exponent.

## What is not claimed

* The conductivities are still constant in the layer. A layer that varies in an unknown way is not
  covered. With no layer at all, uniqueness from an arbitrary patch in dimension three was listed
  as open by Kenig and Salo (arXiv 1302.4218, Section 8).
* `K`, `τ`, `ε₀` are not computed; `K` and `τ` in step 4 are existence statements through
  `probeGap ≠ 0`, and `τ` is extremely small.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D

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

/-! ## Small functionals are Laplacians of small functions -/

theorem gradVec_contDiff {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin 3) :
    ContDiff ℝ ∞ fun x => gradVec φ x j :=
  contDiff_fderiv_apply' hφ _

theorem laplacian_eq_sum_grad {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : R3) :
    Δ φ x = ∑ i : Fin 3, gradVec (fun z => gradVec φ z i) x i := by
  rw [laplacian_eq_sum_secondDeriv (contDiff_two_of_top hφ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [secondDeriv, gradVec, EuclideanSpace.basisFun_apply]

theorem integral_mul_grad {f g : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (j : Fin 3) :
    ∫ x, f x * gradVec g x j = -∫ x, gradVec f x j * g x := by
  have hg' : HasCompactSupport fun x => gradVec g x j := hasCompactSupport_fderiv_apply' hgc _
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((gradVec_contDiff hf j).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      hgc.mul_left)
    ((hf.continuous.mul (gradVec_contDiff hg j).continuous).integrable_of_hasCompactSupport
      hg'.mul_left)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

/-- Poincaré's inequality in a ball, from one partial derivative. -/
theorem integral_sq_le_grad {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) {c : R3} {r : ℝ}
    (hs : tsupport φ ⊆ ball c r) (j : Fin 3) :
    ∫ x, φ x ^ 2 ≤ 4 * r ^ 2 * ∫ x, gradVec φ x j ^ 2 := by
  have hc : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c r)
      ((subset_tsupport _).trans (hs.trans ball_subset_closedBall))
  have hc' : HasCompactSupport fun x => gradVec φ x j := hasCompactSupport_fderiv_apply' hc _
  have hcd := gradVec_contDiff hφ j
  have hl : ContDiff ℝ ∞ fun x : R3 => x j - c j := by fun_prop
  have hI : ∀ {f : R3 → ℝ}, Continuous f → HasCompactSupport f → Integrable fun x => f x ^ 2 :=
    fun {f} h1 h2 => by
      simp only [sq]; exact (h1.mul h1).integrable_of_hasCompactSupport h2.mul_left
  have hsq : ContDiff ℝ ∞ fun x => φ x * φ x := hφ.mul hφ
  have h := integral_mul_grad hl hsq hc.mul_left j
  have h1 : ∀ x : R3, gradVec (fun x : R3 => x j - c j) x j = 1 := fun x => by
    have : (fun x : R3 => x j - c j) =
        fun x => (EuclideanSpace.proj j : R3 →L[ℝ] ℝ) x - c j := rfl
    rw [gradVec, this, fderiv_sub_const, ContinuousLinearMap.fderiv]
    simp
  have h2 : ∀ x, gradVec (fun x => φ x * φ x) x j = 2 * φ x * gradVec φ x j := fun x => by
    have hd := hφ.differentiable (by simp) x
    simp only [gradVec]
    rw [fderiv_fun_mul hd hd]
    simp; ring
  simp only [h1, h2, one_mul] at h
  have h3 : ∫ x, φ x ^ 2 ≤ ∫ x, (1 / 2 * φ x ^ 2 + 2 * r ^ 2 * gradVec φ x j ^ 2) := by
    have e : ∫ x, φ x ^ 2 = ∫ x, -((x j - c j) * (2 * φ x * gradVec φ x j)) := by
      rw [integral_neg, h, neg_neg]; exact integral_congr_ae (ae_of_all _ fun x => sq (φ x))
    rw [e]
    refine integral_mono ?_ (((hI hφ.continuous hc).const_mul _).add
      ((hI hcd.continuous hc').const_mul _)) fun x => ?_
    · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (hl.continuous.mul ((continuous_const.mul hφ.continuous).mul hcd.continuous)).neg
      · exact (hc'.mul_left (f := fun x => 2 * φ x)).mul_left.neg
    · by_cases hx : x ∈ ball c r
      · have h4 : |x j - c j| ≤ r := by
          have := PiLp.norm_apply_le (x - c) j
          rw [mem_ball, dist_eq_norm] at hx
          simpa using this.trans hx.le
        have h5 : (x j - c j) ^ 2 ≤ r ^ 2 := sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2
        change -((x j - c j) * (2 * φ x * gradVec φ x j)) ≤
          1 / 2 * φ x ^ 2 + 2 * r ^ 2 * gradVec φ x j ^ 2
        nlinarith [sq_nonneg (φ x + 2 * ((x j - c j) * gradVec φ x j)),
          mul_le_mul_of_nonneg_right h5 (sq_nonneg (gradVec φ x j))]
      · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
        simp only [h0]
        have : 0 ≤ 2 * r ^ 2 * gradVec φ x j ^ 2 := by positivity
        simpa using this
  rw [integral_add ((hI hφ.continuous hc).const_mul _) ((hI hcd.continuous hc').const_mul _),
    integral_const_mul, integral_const_mul] at h3
  linarith

/-- On functions supported in a ball the Laplacian controls the whole `H¹` norm. -/
theorem h1_le_laplacian {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) {c : R3} {r : ℝ} (hr : 0 < r)
    (hs : tsupport φ ⊆ ball c r) :
    (∫ x, φ x ^ 2) + ∑ j : Fin 3, ∫ x, gradVec φ x j ^ 2 ≤
      (16 * r ^ 4 + 4 * r ^ 2) * ∫ x, Δ φ x ^ 2 := by
  have hc : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c r)
      ((subset_tsupport _).trans (hs.trans ball_subset_closedBall))
  have hI : ∀ {f : R3 → ℝ}, Continuous f → HasCompactSupport f → Integrable fun x => f x ^ 2 :=
    fun {f} h1 h2 => by
      simp only [sq]; exact (h1.mul h1).integrable_of_hasCompactSupport h2.mul_left
  have hg1 : ∀ i : Fin 3, HasCompactSupport fun x => gradVec φ x i :=
    fun i => hasCompactSupport_fderiv_apply' hc _
  have hcd := gradVec_contDiff hφ
  have hg2 : ∀ i : Fin 3, HasCompactSupport fun x => gradVec (fun z => gradVec φ z i) x i :=
    fun i => hasCompactSupport_fderiv_apply' (hg1 i) _
  have hlap : (Δ φ) = fun x => ∑ i : Fin 3, gradVec (fun z => gradVec φ z i) x i :=
    funext (laplacian_eq_sum_grad hφ)
  have hlc : Continuous (Δ φ) := by
    rw [hlap]; exact continuous_finsetSum _ fun i _ => (gradVec_contDiff (hcd i) i).continuous
  have hls : HasCompactSupport (Δ φ) := by
    refine HasCompactSupport.intro hc fun x hx => ?_
    have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
    rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const]; rfl
  set P := ∫ x, φ x ^ 2 with hP
  set G := ∑ j : Fin 3, ∫ x, gradVec φ x j ^ 2 with hG
  set M := ∫ x, Δ φ x ^ 2 with hM
  have hPG : P ≤ 4 * r ^ 2 * G := by
    refine (integral_sq_le_grad hφ hs 0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Finset.single_le_sum (f := fun j : Fin 3 => ∫ x, gradVec φ x j ^ 2)
      (fun j _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ 0)
  have hGe : G = ∫ x, -(φ x * Δ φ x) := by
    rw [integral_neg, hlap]
    simp only [Finset.mul_sum]
    have hii : ∀ i : Fin 3, Integrable fun x => φ x * gradVec (fun z => gradVec φ z i) x i :=
      fun i => (hφ.continuous.mul (gradVec_contDiff (hcd i) i).continuous
        ).integrable_of_hasCompactSupport (hg2 i).mul_left
    rw [integral_finsetSum _ fun i _ => hii i, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_grad hφ (hcd i) (hg1 i) i, neg_neg]
    exact integral_congr_ae (ae_of_all _ fun x => sq (gradVec φ x i))
  have hGM : G ≤ 1 / (8 * r ^ 2) * P + 2 * r ^ 2 * M := by
    rw [hGe, hP, hM, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hI hφ.continuous hc).const_mul _) ((hI hlc hls).const_mul _)]
    refine integral_mono ((hφ.continuous.mul hlc).neg.integrable_of_hasCompactSupport
      hls.mul_left.neg) (((hI hφ.continuous hc).const_mul _).add ((hI hlc hls).const_mul _))
      fun x => ?_
    change -(φ x * Δ φ x) ≤ 1 / (8 * r ^ 2) * φ x ^ 2 + 2 * r ^ 2 * Δ φ x ^ 2
    have e : 1 / (8 * r ^ 2) * φ x ^ 2 + 2 * r ^ 2 * Δ φ x ^ 2 + φ x * Δ φ x =
        1 / (8 * r ^ 2) * (φ x + 4 * r ^ 2 * Δ φ x) ^ 2 := by field_simp; ring
    have : 0 ≤ 1 / (8 * r ^ 2) * (φ x + 4 * r ^ 2 * Δ φ x) ^ 2 := by positivity
    linarith
  have h1 : 1 / (8 * r ^ 2) * P ≤ G / 2 := by
    calc _ ≤ 1 / (8 * r ^ 2) * (4 * r ^ 2 * G) := by gcongr
      _ = _ := by field_simp; ring
  have h2 : G ≤ 4 * r ^ 2 * M := by linarith
  have h3 : 4 * r ^ 2 * G ≤ 4 * r ^ 2 * (4 * r ^ 2 * M) := by gcongr
  have h4 : (16 * r ^ 4 + 4 * r ^ 2) * M = 4 * r ^ 2 * (4 * r ^ 2 * M) + 4 * r ^ 2 * M := by ring
  linarith

/-- **Small functionals have small sources.** A linear functional on the test functions of a ball
that is bounded by `η ‖Δφ‖` is `φ ↦ ∫ z Δφ` for some `z` with `‖z‖_{L²} ≤ η`. -/
theorem exists_source {c : R3} {r η : ℝ} (hη : 0 ≤ η)
    (D : (R3 → ℝ) → ℝ)
    (hadd : ∀ φ ψ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball c r → ContDiff ℝ ∞ ψ →
      tsupport ψ ⊆ ball c r → D (φ + ψ) = D φ + D ψ)
    (hsmul : ∀ (a : ℝ) (φ : R3 → ℝ), ContDiff ℝ ∞ φ → tsupport φ ⊆ ball c r →
      D (a • φ) = a * D φ)
    (hD : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball c r →
      |D φ| ≤ η * Real.sqrt (∫ x, Δ φ x ^ 2)) :
    ∃ z : R3 → ℝ, MemLp z 2 volume ∧ ∫ x, z x ^ 2 ≤ η ^ 2 ∧
      ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball c r → ∫ x, z x * Δ φ x = D φ := by
  have hcs : ∀ {φ : R3 → ℝ}, tsupport φ ⊆ ball c r → HasCompactSupport φ := fun hs =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c r)
      ((subset_tsupport _).trans (hs.trans ball_subset_closedBall))
  have hmem : ∀ {φ : R3 → ℝ}, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball c r →
      MemLp (Δ φ) 2 volume := by
    intro φ hφ hs
    have hlc : Continuous (Δ φ) := by
      rw [show (Δ φ) = fun x => ∑ i : Fin 3, gradVec (fun z => gradVec φ z i) x i from
        funext (laplacian_eq_sum_grad hφ)]
      exact continuous_finsetSum _ fun i _ =>
        (gradVec_contDiff (gradVec_contDiff hφ i) i).continuous
    refine hlc.memLp_of_hasCompactSupport (HasCompactSupport.intro (hcs hs) fun x hx => ?_)
    have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
    rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const]; rfl
  let S : Submodule ℝ (R3 → ℝ) :=
    { carrier := {φ | ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ ball c r}
      add_mem' := fun {φ ψ} h1 h2 => ⟨h1.1.add h2.1,
        (tsupport_add φ ψ).trans (union_subset h1.2 h2.2)⟩
      zero_mem' := ⟨contDiff_const, by simp [tsupport]⟩
      smul_mem' := fun a φ h => ⟨h.1.const_smul a, (closure_mono
        (Function.support_const_smul_subset a φ)).trans h.2⟩ }
  let T : S →ₗ[ℝ] Lp ℝ 2 (volume : Measure R3) :=
    { toFun := fun φ => (hmem φ.2.1 φ.2.2).toLp _
      map_add' := fun φ ψ => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
        exact (contDiff_two_of_top φ.2.1).contDiffAt.laplacian_add
          (contDiff_two_of_top ψ.2.1).contDiffAt
      map_smul' := fun a φ => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
        exact laplacian_smul a (contDiff_two_of_top φ.2.1).contDiffAt }
  let D' : S →ₗ[ℝ] ℝ :=
    { toFun := fun φ => D φ
      map_add' := fun φ ψ => hadd φ ψ φ.2.1 φ.2.2 ψ.2.1 ψ.2.2
      map_smul' := fun a φ => hsmul a φ φ.2.1 φ.2.2 }
  have hnT : ∀ φ : S, ‖T φ‖ = Real.sqrt (∫ x, Δ (φ : R3 → ℝ) x ^ 2) := fun φ => by
    rw [← Real.sqrt_sq (norm_nonneg (T φ)), ← real_inner_self_eq_norm_sq,
      MeasureTheory.L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(hmem φ.2.1 φ.2.2).coeFn_toLp] with x hx
    change inner ℝ ((hmem φ.2.1 φ.2.2).toLp _ x) ((hmem φ.2.1 φ.2.2).toLp _ x) = _
    rw [hx]; simp [sq]
  have hDT : ∀ φ : S, |D' φ| ≤ η * ‖T φ‖ := fun φ => by
    rw [hnT]; exact hD φ φ.2.1 φ.2.2
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 T.surjective_rangeRestrict)
  have hs' : ∀ y, T (s y) = y := fun y => by
    have := LinearMap.congr_fun hs y
    simpa using congrArg Subtype.val this
  let f : LinearMap.range T →L[ℝ] ℝ := (D'.comp s).mkContinuous η fun y => by
    have := hDT (s y); rw [hs'] at this; simpa using this
  obtain ⟨g, hg, hgn⟩ := _root_.exists_extension_norm_eq _ f
  let z := (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure R3))).symm g
  have hzn : ‖z‖ ≤ η := by
    rw [LinearIsometryEquiv.norm_map, hgn]; exact LinearMap.mkContinuous_norm_le _ hη _
  refine ⟨z, Lp.memLp z, ?_, fun φ hφ hsφ => ?_⟩
  · have : ∫ x, z x ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun x => by simp [sq])
    rw [this]; exact pow_le_pow_left₀ (norm_nonneg _) hzn 2
  · let φ' : S := ⟨φ, hφ, hsφ⟩
    have h1 : g (T φ') = D φ := by
      have h2 := hg ⟨T φ', φ', rfl⟩
      rw [h2]
      change D' (s ⟨T φ', φ', rfl⟩) = D' φ'
      have h3 := hDT (s ⟨T φ', φ', rfl⟩ - φ')
      rw [map_sub, map_sub, hs', sub_self, norm_zero, mul_zero] at h3
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h3)
    rw [← h1, ← InnerProductSpace.toDual_symm_apply (y := g), MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hmem hφ hsφ).coeFn_toLp] with x hx
    change _ = inner ℝ (z x) ((hmem hφ hsφ).toLp _ x)
    rw [hx]; simp [mul_comm]

/-! ## Crossing the output patch -/

theorem hasCompactSupport_of_ball {φ : R3 → ℝ} {c : R3} {r : ℝ} (hs : tsupport φ ⊆ ball c r) :
    HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c r)
    ((subset_tsupport _).trans (hs.trans ball_subset_closedBall))

theorem laplacian_eq_zero_of_notMem {φ : R3 → ℝ} {x : R3} (hx : x ∉ tsupport φ) :
    Δ φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const]; rfl

theorem continuous_laplacian {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) : Continuous (Δ φ) := by
  rw [show (Δ φ) = fun x => ∑ i : Fin 3, gradVec (fun z => gradVec φ z i) x i from
    funext (laplacian_eq_sum_grad hφ)]
  exact continuous_finsetSum _ fun i _ =>
    (gradVec_contDiff (gradVec_contDiff hφ i) i).continuous

/-- `v` has zero trace on the part of `∂Q_L` inside the ball: the integration by parts formula
holds against every test function of the ball, with no boundary term. -/
def ZeroTraceIn (L : ℝ) (v : H1Box3 L) (p : R3) (s : ℝ) : Prop :=
  ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball p s → ∀ j : Fin 3,
    ∫ x, (h1c v 0 x * gradVec φ x j + h1c v j.succ x * φ x) ∂(μBox3 L) = 0

/-- With zero trace the energy pairing is minus the weak Laplacian, also across the boundary. -/
theorem bilin_eq_neg_laplacian {L : ℝ} (hL : 0 < L) {v : H1Box3 L} {p : R3} {s : ℝ}
    (hv : ZeroTraceIn L v p s) {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ ball p s) :
    h1AnisoBilin L (fun _ => 1) v (embH1 L hL φ (contDiff_one_of_top hφ)) =
      -∫ x, h1c v 0 x * Δ φ x ∂(μBox3 L) := by
  have hc := hasCompactSupport_of_ball hs
  have hcd := gradVec_contDiff hφ
  have hg1 : ∀ i : Fin 3, HasCompactSupport fun x => gradVec φ x i :=
    fun i => hasCompactSupport_fderiv_apply' hc _
  have hg2 : ∀ i : Fin 3, HasCompactSupport fun x => gradVec (fun z => gradVec φ z i) x i :=
    fun i => hasCompactSupport_fderiv_apply' (hg1 i) _
  have hsi : ∀ i : Fin 3, tsupport (fun x => gradVec φ x i) ⊆ ball p s := fun i =>
    ((closure_mono fun x hx => Function.mem_support.mpr fun h0 =>
      (Function.mem_support.mp hx) (by simp [gradVec, h0])).trans
      (tsupport_fderiv_subset ℝ)).trans hs
  have hi1 : ∀ i : Fin 3, Integrable (fun x => h1c v i.succ x * gradVec φ x i) (μBox3 L) :=
    fun i => integrable_component_mul v i.succ (hcd i).continuous (hg1 i)
  have hi2 : ∀ i : Fin 3, Integrable
      (fun x => h1c v 0 x * gradVec (fun z => gradVec φ z i) x i) (μBox3 L) :=
    fun i => integrable_component_mul v 0 (gradVec_contDiff (hcd i) i).continuous (hg2 i)
  have e1 : h1AnisoBilin L (fun _ => 1) v (embH1 L hL φ (contDiff_one_of_top hφ)) =
      ∫ x, ∑ i : Fin 3, h1c v i.succ x * gradVec φ x i ∂(μBox3 L) := by
    rw [h1AnisoBilin_one_eq]
    refine integral_congr_ae ?_
    filter_upwards [h1c_embH1_ae hL (contDiff_one_of_top hφ)] with x hx
    exact Finset.sum_congr rfl fun i _ => by rw [hx.2 i]
  have e2 : ∫ x, h1c v 0 x * Δ φ x ∂(μBox3 L) =
      ∫ x, ∑ i : Fin 3, h1c v 0 x * gradVec (fun z => gradVec φ z i) x i ∂(μBox3 L) :=
    integral_congr_ae (ae_of_all _ fun x => by
      simp only [laplacian_eq_sum_grad hφ, Finset.mul_sum])
  rw [e1, e2, integral_finsetSum _ fun i _ => hi1 i, integral_finsetSum _ fun i _ => hi2 i,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hv _ (hcd i) (hsi i) i
  rw [integral_add (hi2 i) (hi1 i)] at h
  linarith

/-- **Crossing the patch.** Let `v` have zero trace on `∂Q_L ∩ B(p, s)`, and let its flux through
that patch be small: the energy pairing with test functions of `B(p, s)` is at most `η ‖Δφ‖`.
Then `v` is small in a ball inside the box. No regularity of the boundary is used: extended by
zero, `v` is a harmonic function plus an error of size `η`, and it vanishes outside the box, so
the three-ball inequality carries smallness from outside to inside. -/
theorem crossing {L : ℝ} (hL : 0 < L) {v : H1Box3 L} {p : R3} (hp : IsBoxBdryPoint L p) {s : ℝ}
    (hs : 0 < s) (hv : ZeroTraceIn L v p s) {η V : ℝ} (hη : 0 ≤ η)
    (hD : ∀ φ : R3 → ℝ, ∀ hφ : ContDiff ℝ ∞ φ, tsupport φ ⊆ ball p s →
      |h1AnisoBilin L (fun _ => 1) v (embH1 L hL φ (contDiff_one_of_top hφ))| ≤
        η * Real.sqrt (∫ x, Δ φ x ^ 2))
    (hV : ∫ x, h1c v 0 x ^ 2 ∂(μBox3 L) ≤ V) {t ρ : ℝ} {N : ℕ} (hρ : 0 < ρ)
    (hρt : ρ < t * (L / 2)) (hts : t * L + 4 * ρ ≤ s / 2) (hN : 2 * (t * L) ≤ N * ρ)
    (hN0 : 0 < N) :
    ∫ x in closedBall ((1 - t) • p) ρ, (boxSetND b3 L).indicator (h1c v 0) x ^ 2 ≤
      2 * ((2 * η ^ 2) ^ (chainExponent ^ N) * (2 * V + 2 * η ^ 2) ^ (1 - chainExponent ^ N)) +
        2 * η ^ 2 := by
  have ht : 0 < t := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity : 0 ≤ L / 2)
    linarith
  have hBm := measurableSet_boxSetND b3 L
  set w : R3 → ℝ := (boxSetND b3 L).indicator (h1c v 0) with hw
  have hwL : MemLp w 2 volume :=
    (memLp_indicator_iff_restrict hBm.nullMeasurableSet).2 (memLp_h1c L v 0)
  have hwV : ∫ x, w x ^ 2 ≤ V := by
    refine le_trans (le_of_eq ?_) hV
    rw [← integral_indicator hBm]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ boxSetND b3 L <;> simp [hw, hx]
  have hwI : ∀ f : R3 → ℝ, ∫ x, w x * f x = ∫ x, h1c v 0 x * f x ∂(μBox3 L) := fun f => by
    rw [← integral_indicator hBm]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ boxSetND b3 L <;> simp [hw, hx]
  have hΔL : ∀ {φ : R3 → ℝ}, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball p s → MemLp (Δ φ) 2 volume :=
    fun hφ hs' => (continuous_laplacian hφ).memLp_of_hasCompactSupport
      (HasCompactSupport.intro (hasCompactSupport_of_ball hs')
        fun x hx => laplacian_eq_zero_of_notMem hx)
  have hii : ∀ {f φ : R3 → ℝ}, MemLp f 2 volume → ContDiff ℝ ∞ φ → tsupport φ ⊆ ball p s →
      Integrable fun x => f x * Δ φ x := fun hf hφ hs' => hf.integrable_mul (hΔL hφ hs')
  -- the source of the flux functional
  obtain ⟨z, hz, hzη, hzD⟩ := exists_source (c := p) (r := s) hη (fun φ => -∫ x, w x * Δ φ x)
    (fun φ ψ hφ h1 hψ h2 => by
      have e : ∫ x, w x * Δ (φ + ψ) x = ∫ x, (w x * Δ φ x + w x * Δ ψ x) :=
        integral_congr_ae (ae_of_all _ fun x => by
          change w x * Δ (φ + ψ) x = _
          rw [(contDiff_two_of_top hφ).contDiffAt.laplacian_add
            (contDiff_two_of_top hψ).contDiffAt, mul_add])
      rw [e, integral_add (hii hwL hφ h1) (hii hwL hψ h2)]
      ring)
    (fun a φ hφ h1 => by
      have e : ∫ x, w x * Δ (a • φ) x = ∫ x, a * (w x * Δ φ x) :=
        integral_congr_ae (ae_of_all _ fun x => by
          change w x * Δ (a • φ) x = _
          rw [laplacian_smul a (contDiff_two_of_top hφ).contDiffAt, smul_eq_mul]; ring)
      rw [e, integral_const_mul]; ring)
    (fun φ hφ h1 => by
      have := hD φ hφ h1
      rwa [bilin_eq_neg_laplacian hL hv hφ h1, ← hwI] at this)
  -- the harmonic representative of `w + z`
  have huL : MemLp (fun x => w x + z x) 2 volume := hwL.add hz
  obtain ⟨U, hU, hUh, hUe⟩ := exists_smooth_harmonic_rep_ball_of_weak (u := fun x => w x + z x)
    hs (huL.locallyIntegrable one_le_two |>.integrableOn_isCompact
      (isCompact_closedBall p s) |>.mono_set ball_subset_closedBall) fun φ hφ h1 => by
      have e : ∫ x in ball p s, (w x + z x) * Δ φ x = ∫ x, (w x + z x) * Δ φ x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [laplacian_eq_zero_of_notMem fun h => hx (h1 h), mul_zero]
      have h2 := hzD φ hφ h1
      rw [e]
      simp only [add_mul]
      rw [integral_add (hii hwL hφ h1) (hii hz hφ h1), h2]
      ring
  have hUw : ∀ᵐ x ∂(volume : Measure R3), x ∈ ball p (s / 2) → U x = w x + z x :=
    (ae_restrict_iff' measurableSet_ball).1 hUe
  have hw2 : Integrable fun x => w x ^ 2 := integrable_sq_of_memLp hwL
  have hz2 : Integrable fun x => z x ^ 2 := integrable_sq_of_memLp hz
  -- geometry
  have hpn : ‖p‖ ≤ L := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left hL.le, Fin.sum_univ_three]
    have : ∀ k, ‖p k‖ ^ 2 ≤ (L / 2) ^ 2 := fun k =>
      pow_le_pow_left₀ (norm_nonneg _) (hp.1 k) 2
    nlinarith [this 0, this 1, this 2]
  have hU2 : ∀ {A : Set R3}, MeasurableSet A → A ⊆ ball p (s / 2) →
      ∫ x in A, U x ^ 2 ≤ 2 * (∫ x in A, w x ^ 2) + 2 * η ^ 2 := by
    intro A hA hsub
    have h1 : ∫ x in A, U x ^ 2 ≤ ∫ x in A, (2 * w x ^ 2 + 2 * z x ^ 2) := by
      have e : ∫ x in A, U x ^ 2 = ∫ x in A, (w x + z x) ^ 2 := by
        refine setIntegral_congr_ae hA ?_
        filter_upwards [hUw] with x hx hxA
        rw [hx (hsub hxA)]
      rw [e]
      exact integral_mono (integrable_sq_of_memLp huL).integrableOn
        ((hw2.const_mul 2).add (hz2.const_mul 2)).integrableOn
        fun x => by change (w x + z x) ^ 2 ≤ _; nlinarith [sq_nonneg (w x - z x)]
    rw [integral_add (hw2.const_mul 2).integrableOn (hz2.const_mul 2).integrableOn,
      integral_const_mul, integral_const_mul] at h1
    have h2 : ∫ x in A, z x ^ 2 ≤ η ^ 2 :=
      (setIntegral_le_integral hz2 (ae_of_all _ fun x => sq_nonneg _)).trans hzη
    linarith
  have hseg : ∀ x ∈ segment ℝ ((1 + t) • p) ((1 - t) • p), dist x p ≤ t * L := by
    have hc : Convex ℝ (closedBall p (t * L)) := convex_closedBall _ _
    have h1 : (1 + t) • p ∈ closedBall p (t * L) := by
      rw [mem_closedBall, dist_eq_norm, show (1 + t) • p - p = t • p by module, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      gcongr
    have h2 : (1 - t) • p ∈ closedBall p (t * L) := by
      rw [mem_closedBall, dist_eq_norm, show (1 - t) • p - p = (-t) • p by module, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos ht]
      gcongr
    exact fun x hx => hc.segment_subset h1 h2 hx
  have hball : ∀ x ∈ segment ℝ ((1 + t) • p) ((1 - t) • p),
      ball x (4 * ρ) ⊆ ball p (s / 2) := fun x hx =>
    ball_subset_ball' (by linarith [hseg x hx])
  have hcball : ∀ x ∈ segment ℝ ((1 + t) • p) ((1 - t) • p), ∀ r < 4 * ρ,
      closedBall x r ⊆ ball p (s / 2) := fun x hx r hr =>
    (closedBall_subset_ball hr).trans (hball x hx)
  -- outside the box `w = 0`
  have hout : ∫ x in closedBall ((1 + t) • p) ρ, w x ^ 2 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    obtain ⟨-, k, hk⟩ := hp
    have hxB : x ∉ boxSetND b3 L := fun hxB => by
      have h1 : |x k| ≤ L / 2 := by
        have h := hxB k
        rw [show ⟪b3 k, x⟫ = x k by simp [b3, EuclideanSpace.inner_single_left]] at h
        exact abs_le.2 ⟨by linarith [h.1], h.2⟩
      have h2 := PiLp.norm_apply_le (x - (1 + t) • p) k
      rw [mem_closedBall, dist_eq_norm] at hx
      have h3 : |x k - (1 + t) * p k| ≤ ρ := by simpa using h2.trans hx
      have h4 : |(1 + t) * p k| = (1 + t) * (L / 2) := by
        rw [abs_mul, hk, abs_of_pos (by linarith)]
      have h5 := abs_sub_abs_le_abs_sub ((1 + t) * p k) (x k)
      rw [abs_sub_comm] at h5
      linarith
    simp [hw, hxB]
  have hx0 := left_mem_segment ℝ ((1 + t) • p) ((1 - t) • p)
  have hx1 := right_mem_segment ℝ ((1 + t) • p) ((1 - t) • p)
  have hV0 : 0 ≤ V := (integral_nonneg fun x => sq_nonneg _).trans hwV
  have hch := segment_chain (w := U) (F := segment ℝ ((1 + t) • p) ((1 - t) • p)) hN0 hρ
    (M := 2 * V + 2 * η ^ 2) (δ := 2 * η ^ 2) (by positivity) (by positivity)
    (fun x hx => ⟨U, hU, fun y hy => hUh y (hball x hx hy), ae_of_all _ fun _ => rfl⟩)
    (fun x hx => (hU2 measurableSet_closedBall (hcball x hx _ (by linarith))).trans (by
      have := (setIntegral_le_integral (s := closedBall x (3 * ρ)) hw2
        (ae_of_all _ fun x => sq_nonneg _)).trans hwV
      linarith)) subset_rfl (by
      rw [show (1 - t) • p - (1 + t) • p = (-(2 * t)) • p by module, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      calc 2 * t * ‖p‖ ≤ 2 * t * L := by gcongr
        _ ≤ _ := by linarith)
    ((hU2 measurableSet_closedBall (hcball _ hx0 _ (by linarith))).trans (by rw [hout]; simp))
  -- back to `w = U - z`
  have hback : ∫ x in closedBall ((1 - t) • p) ρ, w x ^ 2 ≤
      ∫ x in closedBall ((1 - t) • p) ρ, (2 * U x ^ 2 + 2 * z x ^ 2) := by
    refine setIntegral_mono_on_ae hw2.integrableOn
      (((integrableOn_sq_closedBall hU.continuous _ _).const_mul 2).add
        (hz2.const_mul 2).integrableOn) measurableSet_closedBall ?_
    filter_upwards [hUw] with x hx hxA
    have := hx (hcball _ hx1 ρ (by linarith) hxA)
    have e : w x = U x - z x := by linarith
    change w x ^ 2 ≤ 2 * U x ^ 2 + 2 * z x ^ 2
    rw [e]; nlinarith [sq_nonneg (U x + z x)]
  rw [integral_add ((integrableOn_sq_closedBall hU.continuous _ _).const_mul 2)
    (hz2.const_mul 2).integrableOn, integral_const_mul, integral_const_mul] at hback
  have h2 : ∫ x in closedBall ((1 - t) • p) ρ, z x ^ 2 ≤ η ^ 2 :=
    (setIntegral_le_integral hz2 (ae_of_all _ fun x => sq_nonneg _)).trans hzη
  linarith

/-! ## From one interior ball to a whole frame -/

/-- `frame_chain` run backwards: smallness at any point of the frame reaches the front point. -/
theorem front_of_frame {w : R3 → ℝ} {r m ρ M δ₀ : ℝ} {N : ℕ} (hN : 0 < N)
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hδ₀ : 0 ≤ δ₀) (hr : 0 < r) (hlen : 4 * m ≤ N * ρ)
    (hrep : ∀ x ∈ frameSet r m, ∃ U : R3 → ℝ, ContDiff ℝ ∞ U ∧
      (∀ y ∈ ball x (4 * ρ), Δ U y = 0) ∧ ∀ᵐ y ∂(volume.restrict (ball x (4 * ρ))), w y = U y)
    (hbig : ∀ x ∈ frameSet r m, ∫ y in closedBall x (3 * ρ), w y ^ 2 ≤ M) {z : R3}
    (hz : z ∈ frameSet r m) (h0 : ∫ y in closedBall z ρ, w y ^ 2 ≤ δ₀) :
    ∫ y in closedBall (frontPoint m) ρ, w y ^ 2 ≤
      δ₀ ^ (chainExponent ^ (4 * N)) * M ^ (1 - chainExponent ^ (4 * N)) := by
  obtain ⟨hθ0, hθ1⟩ := chainExponent_mem
  set t := chainExponent ^ N with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := pow_lt_one₀ hθ0.le hθ1 hN.ne'
  have hm : 0 ≤ m := (hr.trans_le hz.1).le.trans hz.2
  have hfront : supNorm3 (frontPoint m) ≤ m := by
    simp [supNorm3, frontPoint, abs_of_nonneg hm, hm]
  obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, s₄, s₃, s₂, s₁⟩ := frame_path hr hz
  rw [segment_symm] at s₁ s₂ s₃ s₄
  have hzm : supNorm3 z ≤ m := hz.2
  have len : ∀ {a b : R3}, supNorm3 a ≤ m → supNorm3 b ≤ m → ‖b - a‖ ≤ N * ρ :=
    fun ha hb ↦ (norm_sub_le_of_supNorm3 ha hb).trans hlen
  have e₁ := segment_chain hN hρ hM hδ₀ hrep hbig s₁ (len hzm h₁) h0
  have e₂ := segment_chain hN hρ hM (by positivity) hrep hbig s₂ (len h₁ h₂) e₁
  rw [rpow_chain_compose hδ₀ hM ht1.le ht0 ht1] at e₂
  have htt : t * t ≤ 1 := by nlinarith
  have e₃ := segment_chain hN hρ hM (by positivity) hrep hbig s₃ (len h₂ h₃) e₂
  rw [rpow_chain_compose hδ₀ hM htt ht0 ht1] at e₃
  have httt : t * t * t ≤ 1 := by nlinarith [mul_nonneg ht0 ht0]
  have e₄ := segment_chain hN hρ hM (by positivity) hrep hbig s₄ (len h₃ hfront) e₃
  rw [rpow_chain_compose hδ₀ hM httt ht0 ht1] at e₄
  have hp : chainExponent ^ (4 * N) = t * t * t * t := by rw [ht, mul_comm, pow_mul]; ring
  rwa [hp]

/-- **Propagation in the layer.** `v` is harmonic in the part `{‖x‖_∞ ≥ σ}` of the box and small
in one ball centred in the layer; then it is small on a whole frame of the layer. -/
theorem frame_small {L σ ρ : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hρ : 0 < ρ) (h40 : 40 * ρ ≤ L / 2 - σ)
    {v : H1Box3 L}
    (harm : ∀ φ : R3 → ℝ, ∀ hφ : ContDiff ℝ ∞ φ, VanishesBoxBdryR L φ →
      (∀ x, supNorm3 x < σ → ∀ j : Fin 3, gradVec φ x j = 0) →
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
        fun y hy j => by
          have hyn : y ∉ tsupport φ := fun h => by
            have := (supNorm3_mem_ball (hsupp h)).1
            linarith
          have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hyn
          exact gradVec_eq_zero_of_eventuallyEq hev j)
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

/-! ## Reading off the jump of the layer constant -/

/-- The identity energy is linear in the left slot. -/
theorem bilin_one_lin (L a b : ℝ) (u₁ u₂ f : H1Box3 L) :
    h1AnisoBilin L (fun _ => 1) (a • u₁ - b • u₂) f =
      a * h1AnisoBilin L (fun _ => 1) u₁ f - b * h1AnisoBilin L (fun _ => 1) u₂ f := by
  have hs : ∀ (c : ℝ) (u : H1Box3 L), h1AnisoBilin L (fun _ => 1) (c • u) f =
      c * h1AnisoBilin L (fun _ => 1) u f := fun c u => by
    rw [h1AnisoBilin_one_eq, h1AnisoBilin_one_eq, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c u.1] with x hx
    have h : ∀ k : Fin 4, h1c (c • u) k x = c * h1c u k x := fun k => by
      change ((c • u).1 x : EuclideanSpace ℝ (Fin 4)) k = _
      rw [Submodule.coe_smul, hx]; rfl
    simp only [h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [← h1AnisoBilin_one_sub_left, hs, hs]

/-- Against `f` with `∇f = 0` in the cube `{‖x‖_∞ < σ}`, a conductivity equal to `a` outside that
cube acts as the constant `a`. -/
theorem bilin_layer {L σ a : ℝ} {γ : R3 → ℝ} (hγ : ∀ x, σ ≤ supNorm3 x → γ x = a)
    (u f : H1Box3 L)
    (hf : ∀ᵐ x ∂(μBox3 L), supNorm3 x < σ → ∀ j : Fin 3, h1c f j.succ x = 0) :
    h1AnisoBilin L (isoMat3 γ) u f = a * h1AnisoBilin L (fun _ => 1) u f := by
  rw [h1AnisoBilin_one_eq, ← integral_const_mul]
  unfold h1AnisoBilin
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  rw [isoMat3_mulVec_dot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_or_ge (supNorm3 x) σ with h | h
  · change γ x * (h1c u j.succ x * h1c f j.succ x) = a * (h1c u j.succ x * h1c f j.succ x)
    rw [hx h j]; ring
  · rw [hγ x h]

/-- `f - ψ f` for `ψ = 1` near the cube has no gradient in the cube, and `∇(f - ψf)` elsewhere is
`(1 - ψ)∇f - f ∇ψ`. -/
theorem grad_sub_cut {L : ℝ} {ψ : R3 → ℝ} (hψ : ContDiff ℝ 2 ψ) (f : H1Box3 L) :
    ∀ᵐ x ∂(μBox3 L), ∀ j : Fin 3, h1c (f - h1MulSmooth L hψ f) j.succ x =
      (1 - ψ x) * h1c f j.succ x - h1c f 0 x * gradVec ψ x j := by
  filter_upwards [h1c_sub_ae L f (h1MulSmooth L hψ f), h1c_h1MulSmooth_ae L hψ f] with x h1 h2 j
  rw [h1, h2.2]; ring

/-- Multiplication by a cutoff that vanishes on `∂Q_L` maps `H¹` functions with a smooth trace
to `H¹₀`. -/
theorem cut_mem_H10 {L : ℝ} (hL : 0 < L) {ψ : R3 → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψb : VanishesBoxBdryR L ψ) {G : R3 → ℝ} (hG : ContDiff ℝ ∞ G) {v : H1Box3 L} {b : ℝ}
    (hv : v - b • embH1 L hL G (contDiff_one_of_top hG) ∈ H10Box3 L hL) :
    h1MulSmooth L hψ v ∈ H10Box3 L hL := by
  have h1 := h1MulSmooth_mem_H10 hL hψ hv
  have h2 : h1MulSmooth L hψ (embH1 L hL G (contDiff_one_of_top hG)) ∈ H10Box3 L hL := by
    rw [h1MulSmooth_embH1 hL hψ]
    exact embH1_mem_H10Box3 hL (hψ.mul (contDiff_two_of_top hG)) fun j y hy ↦ by
      obtain ⟨h1, h2⟩ := hψb j y hy; simp [h1, h2]
  have h3 : h1MulSmooth L hψ (b • embH1 L hL G (contDiff_one_of_top hG)) =
      b • h1MulSmooth L hψ (embH1 L hL G (contDiff_one_of_top hG)) := by
    apply Subtype.ext
    apply Lp.ext
    rw [Submodule.coe_smul]
    filter_upwards [h1MulSmooth_coeFn_ae L hψ (b • embH1 L hL G (contDiff_one_of_top hG)),
      h1MulSmooth_coeFn_ae L hψ (embH1 L hL G (contDiff_one_of_top hG)),
      Lp.coeFn_smul b (h1MulSmooth L hψ (embH1 L hL G (contDiff_one_of_top hG))).1,
      Lp.coeFn_smul b (embH1 L hL G (contDiff_one_of_top hG)).1] with x h4 h5 h6 h7
    rw [h4, h6, Pi.smul_apply, h5, Submodule.coe_smul, h7, Pi.smul_apply]
    ext k
    refine Fin.cases ?_ (fun j => ?_) k <;> simp [jet4Mul] <;> ring
  rw [h1MulSmooth_sub, h3] at h1
  simpa using Submodule.add_mem _ h1 (Submodule.smul_mem _ b h2)

/-- **The jump through the shell.** Let `v` be harmonic in the layer `{‖x‖_∞ ≥ σ}` with boundary
values `b G`. For two fixed conductivities `β₁`, `β₂`, equal to `1` in the layer, `b` times the
difference of their pairings `⟨(Λ_{β₁} - Λ_{β₂})G, G⟩` is an integral over a shell of the layer
against `v` and `∇v`. So a small `v` forces a small `b`. -/
theorem jump_mul_probe_le {L σ a b₀ b' : ℝ} (hL : 0 < L) (hσ : 0 ≤ a) (hσa : σ < a)
    (hab : a < b₀) (hb : b₀ < b') (hbL : b' ≤ L / 2)
    {β₁ β₂ : R3 → ℝ} (hβ₁ : Continuous β₁) (hβ₂ : Continuous β₂)
    (hb₁ : ∀ x, 1 ≤ β₁ x ∧ β₁ x ≤ 2) (hb₂ : ∀ x, 1 ≤ β₂ x ∧ β₂ x ≤ 2)
    (hl₁ : ∀ x, σ ≤ supNorm3 x → β₁ x = 1) (hl₂ : ∀ x, σ ≤ supNorm3 x → β₂ x = 1)
    {G : R3 → ℝ} (hG : ContDiff ℝ ∞ G) {v : H1Box3 L} {b : ℝ}
    (hv : v - b • embH1 L hL G (contDiff_one_of_top hG) ∈ H10Box3 L hL)
    (harm : ∀ f ∈ H10Box3 L hL,
      (∀ᵐ x ∂(μBox3 L), supNorm3 x < σ → ∀ j : Fin 3, h1c f j.succ x = 0) →
      h1AnisoBilin L (fun _ => 1) v f = 0) :
    let H := weakAnisoDirichletLift hL one_pos (continuous_isoMat3 hβ₁)
        (isAnisoElliptic_isoMat3 hb₁) (embH1 L hL G (contDiff_one_of_top hG)) -
      weakAnisoDirichletLift hL one_pos (continuous_isoMat3 hβ₂)
        (isAnisoElliptic_isoMat3 hb₂) (embH1 L hL G (contDiff_one_of_top hG))
    |b * (weakAnisoDtNPairing hL one_pos (continuous_isoMat3 hβ₁) (isAnisoElliptic_isoMat3 hb₁)
          (embH1 L hL G (contDiff_one_of_top hG)) (embH1 L hL G (contDiff_one_of_top hG)) -
        weakAnisoDtNPairing hL one_pos (continuous_isoMat3 hβ₂) (isAnisoElliptic_isoMat3 hb₂)
          (embH1 L hL G (contDiff_one_of_top hG)) (embH1 L hL G (contDiff_one_of_top hG)))| ≤
      3 * psiSlope a b₀ * (Real.sqrt (h1GradNormSq L H) +
        2 * Real.sqrt (h1ValNormSq L H) * Real.sqrt (3 * zetaSlope σ a b₀ b' ^ 2)) *
        Real.sqrt (∫ x in frameSet σ b', h1c v 0 x ^ 2 ∂(μBox3 L)) := by
  intro H
  set e := embH1 L hL G (contDiff_one_of_top hG)
  obtain ⟨hψ, hψb, hψS, hKψ, hζ, hζ1, hKζ, hζS, hψζ⟩ := shell_inputs (L := L) hσ hσa hab hb
    (hb.le.trans hbL) (S := fun x => supNorm3 x < σ) (fun _ h => h)
  have hζb : VanishesBoxBdryR L (zetaCut σ a b₀ b') := by
    intro j y hy
    have h := vanishesBoxBdryR_psiCut (a := b₀) (b := b') (L := L) (by linarith) hb hbL j y hy
    constructor
    · have := h.1; unfold psiCut at this; unfold zetaCut; rw [this, zero_mul]
    · have := h.2; unfold psiCut at this; unfold zetaCut; rw [this, zero_mul]
  set U₁ := weakAnisoDirichletLift hL one_pos (continuous_isoMat3 hβ₁)
    (isAnisoElliptic_isoMat3 hb₁) e
  set U₂ := weakAnisoDirichletLift hL one_pos (continuous_isoMat3 hβ₂)
    (isAnisoElliptic_isoMat3 hb₂) e
  have hH : H ∈ H10Box3 L hL := by
    have := Submodule.sub_mem _
      (weakAnisoDirichletLift_sub_mem hL one_pos (continuous_isoMat3 hβ₁)
        (isAnisoElliptic_isoMat3 hb₁) e)
      (weakAnisoDirichletLift_sub_mem hL one_pos (continuous_isoMat3 hβ₂)
        (isAnisoElliptic_isoMat3 hb₂) e)
    simpa [H] using this
  set ψ := psiCut a b₀ with hψ_def
  set ζ := zetaCut σ a b₀ b' with hζ_def
  set v' := v - h1MulSmooth L hψ v
  set H' := H - h1MulSmooth L hψ H
  have hv' : v' - b • e ∈ H10Box3 L hL := by
    have := Submodule.sub_mem _ hv (cut_mem_H10 hL hψ hψb hG hv)
    rwa [sub_right_comm] at this
  have hz : ∀ f : H1Box3 L, ∀ᵐ x ∂(μBox3 L), supNorm3 x < σ →
      ∀ j : Fin 3, h1c (f - h1MulSmooth L hψ f) j.succ x = 0 := fun f => by
    filter_upwards [grad_sub_cut hψ f] with x hx hxσ j
    obtain ⟨h1, h2⟩ := hψS x hxσ
    rw [hx, h1, h2]; ring
  -- each pairing, multiplied by `b`, is the energy against `v'`
  have hPk : ∀ {β : R3 → ℝ} (hβ : Continuous β) (hbβ : ∀ x, 1 ≤ β x ∧ β x ≤ 2)
      (_ : ∀ x, σ ≤ supNorm3 x → β x = 1),
      b * weakAnisoDtNPairing hL one_pos (continuous_isoMat3 hβ) (isAnisoElliptic_isoMat3 hbβ)
        e e = h1AnisoBilin L (fun _ => 1) (weakAnisoDirichletLift hL one_pos
          (continuous_isoMat3 hβ) (isAnisoElliptic_isoMat3 hbβ) e) v' := by
    intro β hβ hbβ hlβ
    have h1 := weakAnisoDirichletLift_harmonic hL one_pos (continuous_isoMat3 hβ)
      (isAnisoElliptic_isoMat3 hbβ) e _ hv'
    rw [h1AnisoBilin_sub_right one_pos (continuous_isoMat3 hβ) (isAnisoElliptic_isoMat3 hbβ),
      h1AnisoBilin_smul_right one_pos (continuous_isoMat3 hβ) (isAnisoElliptic_isoMat3 hbβ),
      bilin_layer hlβ _ _ (hz v), one_mul] at h1
    unfold weakAnisoDtNPairing
    linarith
  have hE : b * (weakAnisoDtNPairing hL one_pos (continuous_isoMat3 hβ₁)
        (isAnisoElliptic_isoMat3 hb₁) e e - weakAnisoDtNPairing hL one_pos
        (continuous_isoMat3 hβ₂) (isAnisoElliptic_isoMat3 hb₂) e e) =
      -∫ x, (h1c v 0 x * ∑ j : Fin 3, h1c H j.succ x * gradVec ψ x j -
        h1c H 0 x * ∑ j : Fin 3, h1c v j.succ x * gradVec ψ x j) ∂(μBox3 L) := by
    rw [mul_sub, hPk hβ₁ hb₁ hl₁, hPk hβ₂ hb₂ hl₂, h1AnisoBilin_one_sub_left]
    have h0 := harm H' (Submodule.sub_mem _ hH (h1MulSmooth_mem_H10 hL hψ hH)) (hz H)
    change h1AnisoBilin L (fun _ => 1) H v' = _
    rw [← sub_zero (h1AnisoBilin L (fun _ => 1) H v'), ← h0, h1AnisoBilin_one_eq,
      h1AnisoBilin_one_eq, ← integral_sub (integrable_gradDot L H v') (integrable_gradDot L v H'),
      ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [grad_sub_cut hψ v, grad_sub_cut hψ H] with x h1 h2
    simp only [v', H', h1, h2, Fin.sum_univ_three]
    ring
  -- Caccioppoli for `v`
  have hζv : h1MulSmooth L hζ v ∈ H10Box3 L hL := cut_mem_H10 hL hζ hζb hG hv
  have hcacc := weak_caccioppoli L hζ hζ1 hKζ v (harm _ (h1MulSmooth_mem_H10 hL hζ hζv) (by
    filter_upwards [h1c_h1MulSmooth_ae L hζ (h1MulSmooth L hζ v), h1c_h1MulSmooth_ae L hζ v]
      with x h1 h2 hxσ j
    obtain ⟨h3, h4⟩ := hζS x hxσ
    rw [h1.2, h2.1, h3, h4 j]; ring))
  have hv2 : Integrable (fun x => h1c v 0 x ^ 2) (μBox3 L) :=
    integrable_sq_of_memLp (memLp_h1c L v 0)
  have hsh := abs_shell_integral_le L hζ hKψ hζ1 hψζ v H hcacc
  have i1 := Real.sqrt_le_sqrt (integral_sq_zetaCut_mul_le (a' := σ) (a := a) (b := b₀) (b' := b')
    hσa hb hv2)
  have i2 := Real.sqrt_le_sqrt (integral_sq_mul_grad_zetaCut_le (a' := σ) (a := a) (b := b₀)
    (b' := b') hσa hb hv2)
  rw [Real.sqrt_mul (by positivity)] at i2
  rw [hE, abs_neg]
  refine hsh.trans ?_
  have hs := psiSlope_nonneg hab
  set X := Real.sqrt (∫ x in frameSet σ b', h1c v 0 x ^ 2 ∂(μBox3 L))
  calc _ ≤ 3 * psiSlope a b₀ * (X * Real.sqrt (h1GradNormSq L H) +
        2 * Real.sqrt (h1ValNormSq L H) * (Real.sqrt (3 * zetaSlope σ a b₀ b' ^ 2) * X)) := by
        gcongr
    _ = _ := by ring

/-! ## A fixed input that sees the jump -/

/-- A function whose derivative vanishes on `[-t, t]` has equal values at the ends. -/
theorem eq_of_deriv_eq_zero_on_Icc {F F' : ℝ → ℝ} {t : ℝ}
    (hF : ∀ τ, HasDerivAt F (F' τ) τ) (h0 : ∀ τ, |τ| ≤ t → F' τ = 0) (ht : 0 < t) :
    F t = F (-t) := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope F F' (show -t < t by linarith)
    (fun τ _ => (hF τ).continuousAt.continuousWithinAt) (fun τ _ => hF τ)
  rw [h0 c (abs_le.2 ⟨hc.1.le, hc.2.le⟩), eq_comm, div_eq_zero_iff] at h
  rcases h with h | h <;> linarith

/-- A linear functional in coordinates. -/
theorem clm_apply_eq_sum (l : R3 →L[ℝ] ℝ) (q : R3) :
    l q = ∑ j : Fin 3, q j * l (EuclideanSpace.single j 1) := by
  have h : q = ∑ j : Fin 3, q j • (EuclideanSpace.single j (1 : ℝ) : R3) := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_three]
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- `H¹₀` functions integrate by parts against every smooth function, with no boundary term. -/
theorem h10_ibp {L : ℝ} (hL : 0 < L) {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin 3)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL) :
    ∫ x, (h1c w 0 x * gradVec φ x j + h1c w j.succ x * φ x) ∂(μBox3 L) = 0 := by
  have hφ1 := contDiff_one_of_top hφ
  set T := (memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hφ1 j)).toLp (ibpTestVec φ j)
  have key : ∀ u : H1Box3 L, ∫ x, (h1c u 0 x * gradVec φ x j + h1c u j.succ x * φ x) ∂(μBox3 L) =
      inner ℝ u.1 T := fun u => by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hφ1 j)).coeFn_toLp]
      with x hx
    change _ = inner ℝ (u.1 x : EuclideanSpace ℝ (Fin 4)) (T x)
    rw [hx, inner_ibpTestVec_apply]
  rw [key]
  refine H10Box3_closed_prop hL (P := fun u => inner ℝ u.1 T = 0)
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const)
    (fun e he hb => ?_) w hw
  rw [← key, ← integral_weakGrad_eq_zero (embH1 L hL φ hφ1) he hb j]
  refine integral_congr_ae ?_
  filter_upwards [h1c_embH1_ae hL hφ1, h1c_embH1_ae hL (he.of_le (by norm_num))] with x h1 h2
  change _ = h1c (embH1 L hL φ hφ1) 0 x * gradVec e x j + h1c (embH1 L hL φ hφ1) j.succ x * e x
  rw [h1.1, h1.2, h2.1, h2.2]; ring

/-- Near every boundary point some smooth function has a derivative with nonzero mean over the
box: a bump moved across the boundary changes its integral over the box. -/
theorem exists_flux {L : ℝ} (hL : 0 < L) {q : R3} (hq : IsBoxBdryPoint L q) {s : ℝ}
    (hs : 0 < s) :
    ∃ G : R3 → ℝ, ContDiff ℝ ∞ G ∧ tsupport G ⊆ ball q s ∧
      ∃ j : Fin 3, ∫ x, gradVec G x j ∂(μBox3 L) ≠ 0 := by
  obtain ⟨hqb, k, hk⟩ := hq
  -- a bump of radius `r`, moved by `τ q`, `|τ| ≤ t`
  obtain ⟨t, ht0, ht1, htq⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ t * ‖q‖ ≤ s / 4 := by
    refine ⟨min (1 / 2) (s / 4 / (‖q‖ + 1)), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ s / 4 / (‖q‖ + 1) * (‖q‖ + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = s / 4 := by field_simp
  set r := min (s / 4) (t * (L / 2) / 2) with hr
  have hr0 : 0 < r := by positivity
  have hrs : r ≤ s / 4 := min_le_left _ _
  have hrt : r < t * (L / 2) := (min_le_right _ _).trans_lt (by linarith [mul_pos ht0 hL])
  let f : ContDiffBump (0 : R3) := ⟨r / 2, r, by positivity, by linarith⟩
  have hf : ContDiff ℝ ∞ (f : R3 → ℝ) := f.contDiff
  have hfs : tsupport (f : R3 → ℝ) = closedBall 0 r := f.tsupport_eq
  let g : ℝ → R3 → ℝ := fun τ x => f (x - (1 + τ) • q)
  have hg : ∀ τ, ContDiff ℝ ∞ (g τ) := fun τ => hf.comp (contDiff_id.sub contDiff_const)
  have hgz : ∀ τ x, r ≤ dist x ((1 + τ) • q) → g τ x = 0 := fun τ x hx =>
    f.zero_of_le_dist (by simpa [dist_eq_norm] using hx)
  have hgs : ∀ τ, |τ| ≤ t → tsupport (g τ) ⊆ ball q s := fun τ hτ => by
    have h1 : tsupport (g τ) ⊆ closedBall ((1 + τ) • q) r :=
      closure_minimal (fun x hx => by
        by_contra h
        exact hx (hgz τ x (not_le.1 fun h' => h (mem_closedBall.2 h')).le)) isClosed_closedBall
    refine h1.trans fun x hx => ?_
    have h2 : dist ((1 + τ) • q) q ≤ s / 4 := by
      rw [dist_eq_norm, show (1 + τ) • q - q = τ • q by module, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hτ (norm_nonneg _)).trans htq
    have := dist_triangle x ((1 + τ) • q) q
    rw [mem_closedBall] at hx; rw [mem_ball]; linarith
  by_contra hcon
  push Not at hcon
  have hz : ∀ τ, |τ| ≤ t → ∀ j : Fin 3, ∫ x, gradVec (g τ) x j ∂(μBox3 L) = 0 :=
    fun τ hτ => hcon (g τ) (hg τ) (hgs τ hτ)
  -- the integral over the box does not change along the motion
  let F : ℝ → ℝ := fun τ => ∫ x, g τ x ∂(μBox3 L)
  have hfd : Continuous (fderiv ℝ (f : R3 → ℝ)) := hf.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := hfd.bounded_above_of_compact_support (f.hasCompactSupport.fderiv ℝ)
  have hder : ∀ τ x, HasDerivAt (fun τ => g τ x)
      (-(fderiv ℝ (f : R3 → ℝ) (x - (1 + τ) • q) q)) τ := fun τ x => by
    have h1 : HasDerivAt (fun τ : ℝ => x - (1 + τ) • q) (-q) τ := by
      have := (((hasDerivAt_id τ).const_add (1 : ℝ)).smul_const q).const_sub x
      simpa using this
    have := ((hf.differentiable (by simp)) (x - (1 + τ) • q)).hasFDerivAt.comp_hasDerivAt τ h1
    rw [map_neg] at this
    exact this
  have hF : ∀ τ, HasDerivAt F
      (∫ x, -(fderiv ℝ (f : R3 → ℝ) (x - (1 + τ) • q) q) ∂(μBox3 L)) τ := fun τ => by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μBox3 L)
      (F := fun τ x => g τ x) (bound := fun _ => M * ‖q‖) (s := univ) Filter.univ_mem
      (Eventually.of_forall fun τ => (hg τ).continuous.aestronglyMeasurable)
      ((memLp_two_μBox3_of_continuous L (hg τ).continuous).integrable one_le_two)
      (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x τ _ => ?_) (integrable_const _)
      (ae_of_all _ fun x τ _ => hder τ x)).2
    rw [norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hM _)
  have hF0 : ∀ τ, |τ| ≤ t →
      ∫ x, -(fderiv ℝ (f : R3 → ℝ) (x - (1 + τ) • q) q) ∂(μBox3 L) = 0 := fun τ hτ => by
    have h1 : ∀ x, fderiv ℝ (f : R3 → ℝ) (x - (1 + τ) • q) q =
        ∑ j : Fin 3, q j * gradVec (g τ) x j := fun x => by
      have h2 : fderiv ℝ (g τ) x = fderiv ℝ (f : R3 → ℝ) (x - (1 + τ) • q) :=
        by
        have := fderiv_comp_add_right (𝕜 := ℝ) (f := (f : R3 → ℝ)) (x := x) (-((1 + τ) • q))
        simpa [g, sub_eq_add_neg] using this
      simp only [gradVec, h2]
      exact clm_apply_eq_sum _ q
    rw [integral_neg]
    simp only [h1]
    rw [integral_finsetSum _ fun j _ => ((memLp_two_μBox3_of_continuous L
      (gradVec_contDiff (hg τ) j).continuous).integrable one_le_two).const_mul _]
    simp only [integral_const_mul, hz τ hτ, mul_zero, Finset.sum_const_zero, neg_zero]
  have hconst : F t = F (-t) := by
    have h := eq_of_deriv_eq_zero_on_Icc hF hF0 ht0
    exact h
  -- outside the box the integral is `0`, inside it is positive
  have h1 : F t = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => hgz t x ?_
    by_contra h
    have h2 := (PiLp.norm_apply_le (x - (1 + t) • q) k).trans_lt
      (by simpa [dist_eq_norm] using not_le.1 h)
    have h3 : |x k - (1 + t) * q k| < r := by simpa using h2
    have h4 : |(1 + t) * q k| = (1 + t) * (L / 2) := by
      rw [abs_mul, hk, abs_of_pos (by linarith)]
    have h5 : |x k| ≤ L / 2 := by
      have h := hx k
      rw [show ⟪b3 k, x⟫ = x k by simp [b3, EuclideanSpace.inner_single_left]] at h
      exact abs_le.2 ⟨by linarith [h.1], h.2⟩
    have h6 := abs_sub_abs_le_abs_sub ((1 + t) * q k) (x k)
    rw [abs_sub_comm] at h6
    linarith
  have h2 : 0 < F (-t) := by
    have hin : closedBall ((1 + -t) • q) r ⊆ boxSetND b3 L := by
      refine closedBall_subset_box ?_
      rw [supNorm3_smul, abs_of_pos (by linarith)]
      have : supNorm3 q ≤ L / 2 := by
        obtain ⟨i, hi⟩ := exists_abs_eq_supNorm3 q
        rw [← hi]; exact hqb i
      nlinarith
    have e : F (-t) = ∫ x, g (-t) x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hgz _ x ?_
      by_contra h
      exact hx (hin (mem_closedBall.2 (not_le.1 h).le))
    have e2 : ∫ x, g (-t) x = ∫ x, f x := integral_sub_right_eq_self (fun x => f x) _
    rw [e, e2]
    exact f.integral_pos
  linarith

/-- The six faces of the cube are null sets. -/
theorem ae_supNorm3_lt (L : ℝ) : ∀ᵐ x ∂(μBox3 L), supNorm3 x < L / 2 := by
  have h1 : ∀ i : Fin 3, ∀ᵐ x : R3, x i ≠ L / 2 := fun i => by
    have h := (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae
      (p := fun y : Fin 3 → ℝ => y i ≠ L / 2) (by
        rw [ae_iff, volume_pi]
        simpa using Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) i (L / 2))
    exact h
  rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
  filter_upwards [h1 0, h1 1, h1 2] with x h0 h1 h2 hx
  have key : ∀ i : Fin 3, x i ≠ L / 2 → |x i| < L / 2 := fun i hi => by
    have h := hx i
    rw [show ⟪b3 i, x⟫ = x i by simp [b3, EuclideanSpace.inner_single_left]] at h
    exact abs_lt.2 ⟨by linarith [h.1], lt_of_le_of_ne h.2 hi⟩
  exact max_lt (key 0 h0) (max_lt (key 1 h1) (key 2 h2))

/-- The difference of the pairings of `β ≥ 1` and `1` at `G` is a sum of two energies. If it is
zero, the harmonic extension `U` of `G` has no gradient where `β > 1`. -/
theorem grad_eq_zero_of_pairing_eq {L : ℝ} (hL : 0 < L) {β : R3 → ℝ} (hβ : Continuous β)
    (hb : ∀ x, 1 ≤ β x ∧ β x ≤ 2)
    (h1b : ∀ x : R3, (1 : ℝ) ≤ (fun _ => 1) x ∧ (fun _ => (1 : ℝ)) x ≤ 2)
    (e : H1Box3 L)
    (h : weakAnisoDtNPairing hL one_pos (continuous_isoMat3 hβ) (isAnisoElliptic_isoMat3 hb) e e =
      weakAnisoDtNPairing hL one_pos (continuous_isoMat3 continuous_const)
        (isAnisoElliptic_isoMat3 h1b) e e) :
    ∀ᵐ x ∂(μBox3 L), 1 < β x → ∀ j : Fin 3,
      h1c (weakAnisoDirichletLift hL one_pos (continuous_isoMat3 continuous_const)
        (isAnisoElliptic_isoMat3 h1b) e) j.succ x = 0 := by
  set W := weakAnisoDirichletLift hL one_pos (continuous_isoMat3 hβ) (isAnisoElliptic_isoMat3 hb) e
  set U := weakAnisoDirichletLift hL one_pos (continuous_isoMat3 continuous_const)
    (isAnisoElliptic_isoMat3 h1b) e
  have mW : W - e ∈ H10Box3 L hL := weakAnisoDirichletLift_sub_mem hL one_pos _ _ e
  have mU : U - e ∈ H10Box3 L hL := weakAnisoDirichletLift_sub_mem hL one_pos _ _ e
  have mD : W - U ∈ H10Box3 L hL := by simpa using Submodule.sub_mem _ mW mU
  have e1 := weakAnisoDirichletLift_harmonic hL one_pos (continuous_isoMat3 hβ)
    (isAnisoElliptic_isoMat3 hb) e _ mW
  have e2 := weakAnisoDirichletLift_harmonic hL one_pos (continuous_isoMat3 continuous_const)
    (isAnisoElliptic_isoMat3 h1b) e _ mW
  have e3 := weakAnisoDirichletLift_harmonic hL one_pos (continuous_isoMat3 continuous_const)
    (isAnisoElliptic_isoMat3 h1b) e _ mD
  rw [h1AnisoBilin_sub_right one_pos (continuous_isoMat3 hβ) (isAnisoElliptic_isoMat3 hb)] at e1
  rw [h1AnisoBilin_sub_right one_pos (continuous_isoMat3 continuous_const)
    (isAnisoElliptic_isoMat3 h1b)] at e2 e3
  unfold weakAnisoDtNPairing at h
  have hiso : ∀ u w : H1Box3 L, h1AnisoBilin L (isoMat3 fun _ => 1) u w =
      ∫ x, ∑ j : Fin 3, h1c u j.succ x * h1c w j.succ x ∂(μBox3 L) := fun u w => by
    rw [← h1AnisoBilin_one_eq]
    simpa using bilin_layer (σ := 0) (a := 1) (γ := fun _ => 1) (fun _ _ => rfl) u w
      (ae_of_all _ fun x hx => absurd hx (not_lt.2 (supNorm3_nonneg x)))
  have hWW : h1AnisoBilin L (isoMat3 β) W W =
      ∫ x, β x * ∑ j : Fin 3, h1c W j.succ x * h1c W j.succ x ∂(μBox3 L) := by
    unfold h1AnisoBilin
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [isoMat3_mulVec_dot, Finset.mul_sum]
  have iW : Integrable (fun x => β x * ∑ j : Fin 3, h1c W j.succ x * h1c W j.succ x) (μBox3 L) :=
    (integrable_gradDot L W W).bdd_mul hβ.aestronglyMeasurable (c := 2) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hb x).1])]; exact (hb x).2)
  have hsum : ∫ x, ((β x - 1) * ∑ j : Fin 3, h1c W j.succ x ^ 2 +
      ∑ j : Fin 3, (h1c W j.succ x - h1c U j.succ x) ^ 2) ∂(μBox3 L) = 0 := by
    have e4 : ∀ x, (β x - 1) * ∑ j : Fin 3, h1c W j.succ x ^ 2 +
        ∑ j : Fin 3, (h1c W j.succ x - h1c U j.succ x) ^ 2 =
        β x * ∑ j : Fin 3, h1c W j.succ x * h1c W j.succ x -
          ∑ j : Fin 3, h1c U j.succ x * h1c W j.succ x -
          (∑ j : Fin 3, h1c U j.succ x * h1c W j.succ x -
            ∑ j : Fin 3, h1c U j.succ x * h1c U j.succ x) := fun x => by
      simp only [Fin.sum_univ_three]; ring
    simp only [e4]
    have i1 : Integrable (fun x => β x * ∑ j : Fin 3, h1c W j.succ x * h1c W j.succ x -
        ∑ j : Fin 3, h1c U j.succ x * h1c W j.succ x) (μBox3 L) :=
      iW.sub (integrable_gradDot L U W)
    have i2 : Integrable (fun x => ∑ j : Fin 3, h1c U j.succ x * h1c W j.succ x -
        ∑ j : Fin 3, h1c U j.succ x * h1c U j.succ x) (μBox3 L) :=
      (integrable_gradDot L U W).sub (integrable_gradDot L U U)
    rw [integral_sub i1 i2,
      integral_sub iW (integrable_gradDot L U W),
      integral_sub (integrable_gradDot L U W) (integrable_gradDot L U U), ← hWW, ← hiso, ← hiso]
    linarith
  have hnn : ∀ x, 0 ≤ (β x - 1) * ∑ j : Fin 3, h1c W j.succ x ^ 2 +
      ∑ j : Fin 3, (h1c W j.succ x - h1c U j.succ x) ^ 2 := fun x =>
    add_nonneg (mul_nonneg (by linarith [(hb x).1]) (Finset.sum_nonneg fun j _ => sq_nonneg _))
      (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hint : Integrable (fun x => (β x - 1) * ∑ j : Fin 3, h1c W j.succ x ^ 2 +
      ∑ j : Fin 3, (h1c W j.succ x - h1c U j.succ x) ^ 2) (μBox3 L) := by
    refine Integrable.add ?_ (integrable_finsetSum _ fun j _ =>
      integrable_sq_of_memLp ((memLp_h1c L W j.succ).sub (memLp_h1c L U j.succ)))
    refine (integrable_finsetSum _ fun (j : Fin 3) _ =>
      integrable_sq_of_memLp (memLp_h1c L W j.succ)).bdd_mul
      (hβ.sub continuous_const).aestronglyMeasurable (c := 1) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hb x).1])]; linarith [(hb x).2]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hnn hint).1 hsum] with x hx hβx j
  have hx : (β x - 1) * ∑ j : Fin 3, h1c W j.succ x ^ 2 +
      ∑ j : Fin 3, (h1c W j.succ x - h1c U j.succ x) ^ 2 = 0 := hx
  have hA : 0 ≤ ∑ j : Fin 3, h1c W j.succ x ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hB : 0 ≤ ∑ j : Fin 3, (h1c W j.succ x - h1c U j.succ x) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hA' := mul_nonneg (by linarith : 0 ≤ β x - 1) hA
  have hA0 : ∑ j : Fin 3, h1c W j.succ x ^ 2 = 0 :=
    (mul_eq_zero.1 (by linarith : (β x - 1) * ∑ j : Fin 3, h1c W j.succ x ^ 2 = 0)).resolve_left
      (by linarith)
  have hB0 : ∑ j : Fin 3, (h1c W j.succ x - h1c U j.succ x) ^ 2 = 0 := by linarith
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 hA0 j (Finset.mem_univ j)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 hB0 j (Finset.mem_univ j)
  have h3 := pow_eq_zero_iff (two_ne_zero) |>.1 h1
  have h4 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
  linarith

/-- The probing conductivity: `1` in the layer `{‖x‖_∞ ≥ σ}`, larger than `1` inside. -/
def probeCond (σ : ℝ) (x : R3) : ℝ := 1 + min 1 (max 0 (σ - supNorm3 x))

theorem continuous_probeCond (σ : ℝ) : Continuous (probeCond σ) :=
  continuous_const.add (continuous_const.min (continuous_const.max
    (continuous_const.sub continuous_supNorm3)))

theorem probeCond_bnd (σ : ℝ) (x : R3) : 1 ≤ probeCond σ x ∧ probeCond σ x ≤ 2 := by
  unfold probeCond
  have h1 : 0 ≤ min 1 (max 0 (σ - supNorm3 x)) := le_min zero_le_one (le_max_left _ _)
  have h2 := min_le_left 1 (max 0 (σ - supNorm3 x))
  constructor <;> linarith

theorem probeCond_layer {σ : ℝ} {x : R3} (hx : σ ≤ supNorm3 x) : probeCond σ x = 1 := by
  simp [probeCond, max_eq_left (sub_nonpos.2 hx)]

theorem one_bnd (_ : R3) : (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2 := by norm_num

/-- What the fixed input `G` sees of the probe. -/
def probeGap {L : ℝ} (hL : 0 < L) (σ : ℝ) {G : R3 → ℝ} (hG : ContDiff ℝ ∞ G) : ℝ :=
  weakAnisoDtNPairing hL one_pos (continuous_isoMat3 (continuous_probeCond σ))
      (isAnisoElliptic_isoMat3 (probeCond_bnd σ)) (embH1 L hL G (contDiff_one_of_top hG))
      (embH1 L hL G (contDiff_one_of_top hG)) -
    weakAnisoDtNPairing hL one_pos (continuous_isoMat3 (γ := fun _ => 1) continuous_const)
      (isAnisoElliptic_isoMat3 one_bnd) (embH1 L hL G (contDiff_one_of_top hG))
      (embH1 L hL G (contDiff_one_of_top hG))

/-- **A fixed input that sees the jump.** Near any boundary point there is an input `G`, and a
probe supported as close to the boundary as needed, with `probeGap ≠ 0`. -/
theorem exists_probe {L : ℝ} (hL : 0 < L) {q : R3} (hq : IsBoxBdryPoint L q) {s : ℝ}
    (hs : 0 < s) {σ₀ : ℝ} (hσ₀ : σ₀ < L / 2) :
    ∃ G : R3 → ℝ, ∃ hG : ContDiff ℝ ∞ G, tsupport G ⊆ ball q s ∧
      ∃ σ, σ₀ < σ ∧ σ < L / 2 ∧ probeGap hL σ hG ≠ 0 := by
  obtain ⟨G, hG, hGs, j, hj⟩ := exists_flux hL hq hs
  refine ⟨G, hG, hGs, ?_⟩
  by_contra hcon
  push Not at hcon
  set e := embH1 L hL G (contDiff_one_of_top hG)
  set U := weakAnisoDirichletLift hL one_pos (continuous_isoMat3 (γ := fun _ => 1)
    continuous_const) (isAnisoElliptic_isoMat3 one_bnd) e with hU
  have h1 : ∀ n : ℕ, ∀ᵐ x ∂(μBox3 L),
      supNorm3 x < L / 2 - (L / 2 - σ₀) / (n + 2) → ∀ j : Fin 3, h1c U j.succ x = 0 := fun n => by
    have hd : 0 < L / 2 - σ₀ := by linarith
    have hn : (0 : ℝ) < n + 2 := by positivity
    have h := grad_eq_zero_of_pairing_eq hL (continuous_probeCond (L / 2 - (L / 2 - σ₀) / (n + 2)))
      (probeCond_bnd _) one_bnd e (sub_eq_zero.1 (hcon _ (by
        have : (L / 2 - σ₀) / (n + 2) < L / 2 - σ₀ := div_lt_self hd (by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith)
        linarith) (by have := div_pos hd hn; linarith)))
    filter_upwards [h] with x hx hxσ
    refine hx ?_
    unfold probeCond
    have : 0 < min 1 (max 0 (L / 2 - (L / 2 - σ₀) / (n + 2) - supNorm3 x)) :=
      lt_min one_pos (lt_max_of_lt_right (by linarith))
    linarith
  have h2 : ∀ᵐ x ∂(μBox3 L), h1c U j.succ x = 0 := by
    filter_upwards [ae_all_iff.2 h1, ae_supNorm3_lt L] with x hx hxL
    obtain ⟨n, hn⟩ := exists_nat_gt ((L / 2 - σ₀) / (L / 2 - supNorm3 x))
    refine hx n ?_ j
    have h3 : 0 < L / 2 - supNorm3 x := by linarith
    rw [div_lt_iff₀ h3] at hn
    have : (L / 2 - σ₀) / (n + 2) < L / 2 - supNorm3 x := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  -- but the mean of `∂ⱼU` over the box is that of `∂ⱼG`
  have h3 := h10_ibp hL (φ := fun _ => 1) contDiff_const j
    (weakAnisoDirichletLift_sub_mem hL one_pos (continuous_isoMat3 (γ := fun _ => 1)
      continuous_const) (isAnisoElliptic_isoMat3 one_bnd) e)
  rw [← hU] at h3
  refine hj ?_
  rw [← neg_eq_zero, ← h3, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h2, h1c_sub_ae L U e, h1c_embH1_ae hL (contDiff_one_of_top hG)] with x h4 h5 h6
  rw [h5, h5, h4, h6.2]
  simp [gradVec]

/-! ## Hölder rates -/

/-- `f ε` is at most a constant times a positive power of `ε`, on `0 < ε ≤ 1`. -/
def IsRate (f : ℝ → ℝ) : Prop :=
  ∃ K τ : ℝ, 0 ≤ K ∧ 0 < τ ∧ ∀ ε, 0 < ε → ε ≤ 1 → 0 ≤ f ε ∧ f ε ≤ K * ε ^ τ

theorem IsRate.rpow {f : ℝ → ℝ} (hf : IsRate f) {T : ℝ} (hT : 0 < T) :
    IsRate fun ε => f ε ^ T := by
  obtain ⟨K, τ, hK, hτ, h⟩ := hf
  refine ⟨K ^ T, τ * T, by positivity, by positivity, fun ε h0 h1 => ?_⟩
  obtain ⟨h2, h3⟩ := h ε h0 h1
  refine ⟨Real.rpow_nonneg h2 _, (Real.rpow_le_rpow h2 h3 hT.le).trans (le_of_eq ?_)⟩
  rw [Real.mul_rpow hK (by positivity), ← Real.rpow_mul h0.le]

theorem IsRate.const_mul {f : ℝ → ℝ} (hf : IsRate f) {c : ℝ} (hc : 0 ≤ c) :
    IsRate fun ε => c * f ε := by
  obtain ⟨K, τ, hK, hτ, h⟩ := hf
  refine ⟨c * K, τ, by positivity, hτ, fun ε h0 h1 => ?_⟩
  obtain ⟨h2, h3⟩ := h ε h0 h1
  exact ⟨mul_nonneg hc h2, by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hc⟩

theorem IsRate.add {f g : ℝ → ℝ} (hf : IsRate f) (hg : IsRate g) :
    IsRate fun ε => f ε + g ε := by
  obtain ⟨K, τ, hK, hτ, h⟩ := hf
  obtain ⟨K', τ', hK', hτ', h'⟩ := hg
  refine ⟨K + K', min τ τ', by positivity, lt_min hτ hτ', fun ε h0 h1 => ?_⟩
  obtain ⟨h2, h3⟩ := h ε h0 h1
  obtain ⟨h4, h5⟩ := h' ε h0 h1
  have e1 := Real.rpow_le_rpow_of_exponent_ge h0 h1 (min_le_left τ τ')
  have e2 := Real.rpow_le_rpow_of_exponent_ge h0 h1 (min_le_right τ τ')
  refine ⟨add_nonneg h2 h4, ?_⟩
  rw [add_mul]
  exact add_le_add (h3.trans (by gcongr)) (h5.trans (by gcongr))

/-! ## The jump of the layer constant from two separate patches -/

/-- An open set that meets the boundary of the box contains a second boundary point. -/
theorem exists_ne_bdry {L : ℝ} (hL : 0 < L) {V : Set R3} (hV : IsOpen V) {q : R3} (hq : q ∈ V)
    (hqb : IsBoxBdryPoint L q) (p : R3) : ∃ q' ∈ V, IsBoxBdryPoint L q' ∧ q' ≠ p := by
  by_cases hqp : q = p
  swap
  · exact ⟨q, hq, hqb, hqp⟩
  obtain ⟨hb, k, hk⟩ := hqb
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ k := exists_ne k
  -- move the coordinate `j` towards the middle of the box, or away from `0` if it is `0`
  obtain ⟨d, hd, hdb⟩ : ∃ d : ℝ, d ≠ 0 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, |q j + t * d| ≤ L / 2 := by
    by_cases h0 : q j = 0
    · refine ⟨L / 2, by positivity, fun t ht => ?_⟩
      rw [h0, zero_add, abs_of_pos (mul_pos ht.1 (by positivity))]
      nlinarith [ht.2]
    · refine ⟨-q j, neg_ne_zero.2 h0, fun t ht => ?_⟩
      rw [show q j + t * -q j = (1 - t) * q j by ring, abs_mul, abs_of_pos (by linarith [ht.2])]
      nlinarith [hb j, abs_nonneg (q j), ht.1, ht.2]
  let m : ℝ → R3 := fun t => q + (t * d) • EuclideanSpace.single j (1 : ℝ)
  have hm : Continuous m := by fun_prop
  have hm0 : m 0 = q := by simp [m]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), m t ∈ V :=
    (hm.continuousAt.eventually_mem (hV.mem_nhds (by rwa [hm0]))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht1⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
  have hmj : m t j = q j + t * d := by simp [m]
  have hmi : ∀ i, i ≠ j → m t i = q i := fun i hi => by simp [m, hi]
  refine ⟨m t, ht, ⟨fun i => ?_, k, by rw [hmi k hj.symm, hk]⟩, fun h => ?_⟩
  · by_cases hi : i = j
    · rw [hi, hmj]; exact hdb t ht1
    · rw [hmi i hi]; exact hb i
  · have h1 : m t j = q j := by rw [h, hqp]
    rw [hmj] at h1
    have : t * d = 0 := by linarith
    rcases mul_eq_zero.1 this with h2 | h2
    · exact ht1.1.ne' h2
    · exact hd h2

/-- The `H¹` norm of a test function of a ball is controlled by its Laplacian. -/
theorem boxNorm_le_laplacian {L : ℝ} (hL : 0 < L) {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) {c : R3}
    {r : ℝ} (hr : 0 < r) (hs : tsupport φ ⊆ ball c r) :
    boxNorm L (embH1 L hL φ (contDiff_one_of_top hφ)) ≤
      Real.sqrt (16 * r ^ 4 + 4 * r ^ 2) * Real.sqrt (∫ x, Δ φ x ^ 2) := by
  have hc := hasCompactSupport_of_ball hs
  have hI : ∀ {f : R3 → ℝ}, Continuous f → HasCompactSupport f → Integrable fun x => f x ^ 2 :=
    fun {f} h1 h2 => by
      simp only [sq]; exact (h1.mul h1).integrable_of_hasCompactSupport h2.mul_left
  have hg : ∀ i : Fin 3, Integrable fun x => gradVec φ x i ^ 2 := fun i =>
    hI (gradVec_contDiff hφ i).continuous (hasCompactSupport_fderiv_apply' hc _)
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt (le_trans ?_ (h1_le_laplacian hφ hr hs))
  rw [h1ValNormSq_embH1, h1GradNormSq_embH1, ← integral_finsetSum _ fun i _ => hg i]
  exact add_le_add
    (setIntegral_le_integral (hI hφ.continuous hc) (ae_of_all _ fun x => sq_nonneg _))
    (setIntegral_le_integral (integrable_finsetSum _ fun i _ => hg i)
      (ae_of_all _ fun x => Finset.sum_nonneg fun i _ => sq_nonneg _))

/-- `a₁ u₁ - a₂ u₂`: the two solutions with the same input, weighted by the layer constants. -/
def fluxDiff {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁)
    (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
    (a₁ a₂ : ℝ) (e : H1Box3 L) : H1Box3 L :=
  a₁ • weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁) e -
    a₂ • weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) e

section Flux

variable {L c C σ : ℝ} (hL : 0 < L) (hc : 0 < c) {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁)
  (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
  {a₁ a₂ : ℝ}

/-- Its boundary values are `(a₁ - a₂)` times the input. -/
theorem fluxDiff_sub_mem (e : H1Box3 L) :
    fluxDiff hL hc hγ₁ hγ₂ hb₁ hb₂ a₁ a₂ e - (a₁ - a₂) • e ∈ H10Box3 L hL := by
  have h1 := weakAnisoDirichletLift_sub_mem hL hc (continuous_isoMat3 hγ₁)
    (isAnisoElliptic_isoMat3 hb₁) e
  have h2 := weakAnisoDirichletLift_sub_mem hL hc (continuous_isoMat3 hγ₂)
    (isAnisoElliptic_isoMat3 hb₂) e
  have h := Submodule.sub_mem _ (Submodule.smul_mem _ a₁ h1) (Submodule.smul_mem _ a₂ h2)
  convert h using 1
  unfold fluxDiff
  module

/-- Against `f` with no gradient in the core, its energy is the difference of the two energies. -/
theorem bilin_fluxDiff (hl₁ : ∀ x, σ ≤ supNorm3 x → γ₁ x = a₁)
    (hl₂ : ∀ x, σ ≤ supNorm3 x → γ₂ x = a₂) (e f : H1Box3 L)
    (hf : ∀ᵐ x ∂(μBox3 L), supNorm3 x < σ → ∀ j : Fin 3, h1c f j.succ x = 0) :
    h1AnisoBilin L (fun _ => 1) (fluxDiff hL hc hγ₁ hγ₂ hb₁ hb₂ a₁ a₂ e) f =
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁) e f -
        weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) e f := by
  unfold weakAnisoDtNPairing fluxDiff
  rw [bilin_one_lin, bilin_layer hl₁ _ _ hf, bilin_layer hl₂ _ _ hf]

/-- It is harmonic in the layer. -/
theorem fluxDiff_harmonic (hl₁ : ∀ x, σ ≤ supNorm3 x → γ₁ x = a₁)
    (hl₂ : ∀ x, σ ≤ supNorm3 x → γ₂ x = a₂) (e : H1Box3 L) {f : H1Box3 L}
    (hf0 : f ∈ H10Box3 L hL)
    (hf : ∀ᵐ x ∂(μBox3 L), supNorm3 x < σ → ∀ j : Fin 3, h1c f j.succ x = 0) :
    h1AnisoBilin L (fun _ => 1) (fluxDiff hL hc hγ₁ hγ₂ hb₁ hb₂ a₁ a₂ e) f = 0 := by
  rw [bilin_fluxDiff hL hc hγ₁ hγ₂ hb₁ hb₂ hl₁ hl₂ e f hf]
  unfold weakAnisoDtNPairing
  rw [weakAnisoDirichletLift_harmonic hL hc _ _ e f hf0,
    weakAnisoDirichletLift_harmonic hL hc _ _ e f hf0, sub_zero]

/-- An a priori bound that depends only on the input and the class. -/
theorem norm_fluxDiff_le (hC : 0 ≤ C) (ha₁ : 0 ≤ a₁ ∧ a₁ ≤ C) (ha₂ : 0 ≤ a₂ ∧ a₂ ≤ C)
    (e : H1Box3 L) :
    ‖h1ValLp L (fluxDiff hL hc hγ₁ hγ₂ hb₁ hb₂ a₁ a₂ e)‖ ≤
      2 * C * (Real.sqrt (h1ValNormSq L e) + L * (1 + C / c) * Real.sqrt (h1GradNormSq L e)) := by
  have h1 := weakAnisoDirichletLift_val_le hL hc (continuous_isoMat3 hγ₁)
    (isAnisoElliptic_isoMat3 hb₁) e
  have h2 := weakAnisoDirichletLift_val_le hL hc (continuous_isoMat3 hγ₂)
    (isAnisoElliptic_isoMat3 hb₂) e
  rw [sqrt_h1ValNormSq L (weakAnisoDirichletLift _ _ _ _ _)] at h1 h2
  unfold fluxDiff
  rw [map_sub, map_smul, map_smul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha₁.1,
    abs_of_nonneg ha₂.1]
  have h3 := mul_le_mul ha₁.2 h1 (norm_nonneg _) hC
  have h4 := mul_le_mul ha₂.2 h2 (norm_nonneg _) hC
  linarith

/-- Away from the support of the input it has zero trace. -/
theorem fluxDiff_zeroTrace {G : R3 → ℝ} (hG : ContDiff ℝ ∞ G) {p : R3} {s : ℝ}
    (hGp : Disjoint (tsupport G) (ball p s)) :
    ZeroTraceIn L (fluxDiff hL hc hγ₁ hγ₂ hb₁ hb₂ a₁ a₂
      (embH1 L hL G (contDiff_one_of_top hG))) p s := by
  intro φ hφ hs j
  set e := embH1 L hL G (contDiff_one_of_top hG)
  set v := fluxDiff hL hc hγ₁ hγ₂ hb₁ hb₂ a₁ a₂ e
  rw [← h10_ibp hL hφ j (fluxDiff_sub_mem hL hc hγ₁ hγ₂ hb₁ hb₂ (a₁ := a₁) (a₂ := a₂) e)]
  refine integral_congr_ae ?_
  filter_upwards [h1c_sub_ae L v ((a₁ - a₂) • e), Lp.coeFn_smul (a₁ - a₂) e.1,
    h1c_embH1_ae hL (contDiff_one_of_top hG)] with x h1 h2 h3
  have h4 : ∀ k : Fin 4, h1c ((a₁ - a₂) • e) k x = (a₁ - a₂) * h1c e k x := fun k => by
    change (((a₁ - a₂) • e).1 x : EuclideanSpace ℝ (Fin 4)) k = _
    rw [Submodule.coe_smul, h2]; rfl
  rw [h1, h1, h4, h4, h3.1, h3.2]
  by_cases hx : x ∈ tsupport φ
  · have hx' : x ∉ tsupport G := fun h => disjoint_left.1 hGp h (hs hx)
    have hev : G =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx'
    rw [hev.self_of_nhds, gradVec_eq_zero_of_eventuallyEq hev j]; ring
  · have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
    rw [hev.self_of_nhds, gradVec_eq_zero_of_eventuallyEq hev j]; ring

end Flux

theorem vanishesOffPatch_of_tsupport {L : ℝ} {V : Set R3} {f : R3 → ℝ} (h : tsupport f ⊆ V) :
    VanishesOffPatch L V f := fun _ _ _ hx =>
  image_eq_zero_of_notMem_tsupport fun h' => hx (h h')

/-- **The layer constant from two separate patches.** Two conductivities, each constant off
`B̄(0, R)`, `2R < L`, whose data on the patches `V_D`, `V_N` are `ε`-close, have layer constants
that differ by at most `K ε^τ`. The patches are any two open sets that meet the boundary of the
box; they may be small, disjoint and on different faces. `K` and `τ > 0` depend only on the
patches, `R`, `L` and the bounds `c ≤ γ ≤ C`. -/
theorem layer_constant_abs_sub_le {L c C R : ℝ} (hL : 0 < L) (hc : 0 < c) (hcC : c ≤ C)
    (hRL : 2 * R < L) {V_D V_N : Set R3} (hVD : IsOpen V_D) (hVN : IsOpen V_N)
    (hD : ∃ p ∈ V_D, IsBoxBdryPoint L p) (hN : ∃ p ∈ V_N, IsBoxBdryPoint L p) :
    ∃ K τ : ℝ, 0 ≤ K ∧ 0 < τ ∧ ∀ (γ₁ γ₂ : R3 → ℝ) (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
      (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) (a₁ a₂ ε : ℝ),
      (∀ x, R < ‖x‖ → γ₁ x = a₁) → (∀ x, R < ‖x‖ → γ₂ x = a₂) → 0 < ε → ε ≤ 1 →
      LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N ε →
      |a₁ - a₂| ≤ K * ε ^ τ := by
  obtain ⟨p, hpN, hp⟩ := hN
  obtain ⟨q₀, hq₀, hq₀b⟩ := hD
  obtain ⟨q, hqD, hq, hqp⟩ := exists_ne_bdry hL hVD hq₀ hq₀b p
  have hC : 0 < C := hc.trans_le hcC
  -- the patches contain two disjoint balls
  obtain ⟨r₁, hr₁, hB₁⟩ := Metric.isOpen_iff.1 hVD q hqD
  obtain ⟨r₂, hr₂, hB₂⟩ := Metric.isOpen_iff.1 hVN p hpN
  have hqp' : 0 < dist q p := dist_pos.2 hqp
  set s₀ := min r₁ (dist q p / 2) with hs₀
  have hs₀0 : 0 < s₀ := lt_min hr₁ (by positivity)
  obtain ⟨G, hG, hGs, σ, hσ₀, hσL, hgap⟩ := exists_probe hL hq hs₀0
    (σ₀ := max R 0) (max_lt (by linarith) (by positivity))
  have hσR : R < σ := (le_max_left _ _).trans_lt hσ₀
  have hσ0 : 0 < σ := (le_max_right _ _).trans_lt hσ₀
  set s := min (min r₂ (dist q p / 2)) (L / 2 - σ) with hs
  have hs0 : 0 < s := lt_min (lt_min hr₂ (by positivity)) (by linarith)
  have hsr : s ≤ r₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hsd : s ≤ dist q p / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hsσ : s ≤ L / 2 - σ := min_le_right _ _
  set ρ := s / 160 with hρ
  have hρ0 : 0 < ρ := by positivity
  set t := s / (4 * L) with ht
  have htL : t * L = s / 4 := by rw [ht]; field_simp
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * L / ρ)
  have hN' : 2 * L ≤ N * ρ := ((div_lt_iff₀ hρ0).1 hN).le
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hN'; norm_num at hN'; linarith
    · exact h
  obtain ⟨hθ0, hθ1⟩ := chainExponent_mem
  set T₁ := chainExponent ^ 80 with hT₁
  set T := chainExponent ^ (4 * N) with hT
  have hT₁0 : 0 < T₁ := by positivity
  have hT0 : 0 < T := by positivity
  have hT₁1 : T₁ ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
  have hT1 : T ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
  set e := embH1 L hL G (contDiff_one_of_top hG) with he
  set E := boxNorm L e * Real.sqrt (16 * s ^ 4 + 4 * s ^ 2) with hE
  have hE0 : 0 ≤ E := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  set V := (2 * C * (Real.sqrt (h1ValNormSq L e) +
    L * (1 + C / c) * Real.sqrt (h1GradNormSq L e))) ^ 2 with hV
  have hV0 : 0 ≤ V := sq_nonneg _
  -- the inner frame
  set σ' := σ + 10 * ρ with hσ'
  set b' := L / 2 - 10 * ρ with hb'
  have hsρ : s = 160 * ρ := by rw [hρ]; ring
  have hσb : σ' < b' := by rw [hσ', hb']; linarith
  set a := (2 * σ' + b') / 3 with ha
  set b₀ := (σ' + 2 * b') / 3 with hb₀
  have h1 : σ' < a := by rw [ha]; linarith
  have h2 : a < b₀ := by rw [ha, hb₀]; linarith
  have h3 : b₀ < b' := by rw [hb₀]; linarith
  set H := weakAnisoDirichletLift hL one_pos (continuous_isoMat3 (continuous_probeCond σ))
      (isAnisoElliptic_isoMat3 (probeCond_bnd σ)) e -
    weakAnisoDirichletLift hL one_pos (continuous_isoMat3 (γ := fun _ => 1) continuous_const)
      (isAnisoElliptic_isoMat3 one_bnd) e with hH
  set S := 3 * psiSlope a b₀ * (Real.sqrt (h1GradNormSq L H) +
    2 * Real.sqrt (h1ValNormSq L H) * Real.sqrt (3 * zetaSlope σ' a b₀ b' ^ 2)) with hS
  have hS0 : 0 ≤ S := by have := psiSlope_nonneg h2; positivity
  -- the rate
  set δ : ℝ → ℝ := fun ε => 2 * ((2 * (ε * E) ^ 2) ^ T₁ * (2 * V + 2 * E ^ 2) ^ (1 - T₁)) +
    2 * (ε * E) ^ 2 with hδ
  set F : ℝ → ℝ := fun ε => ((gridN b' ρ + 1) ^ 3 : ℕ) *
    ((δ ε ^ T * V ^ (1 - T)) ^ T * V ^ (1 - T)) with hF
  have hx : IsRate fun ε => 2 * (ε * E) ^ 2 := by
    refine ⟨2 * E ^ 2, 2, by positivity, two_pos, fun ε h0 _ => ⟨by positivity, le_of_eq ?_⟩⟩
    rw [Real.rpow_two]; ring
  have mulr : ∀ {f : ℝ → ℝ} {k : ℝ}, 0 ≤ k → IsRate f → IsRate fun ε => f ε * k :=
    fun hk hf => by simpa only [mul_comm] using hf.const_mul hk
  have hδr : IsRate δ :=
    ((mulr (by positivity) (hx.rpow hT₁0)).const_mul two_pos.le).add hx
  have hFr : IsRate F := (mulr (by positivity) ((mulr (by positivity)
    (hδr.rpow hT0)).rpow hT0)).const_mul (Nat.cast_nonneg _)
  obtain ⟨K, τ, hK, hτ, hrate⟩ := (hFr.rpow (T := 1 / 2) (by norm_num)).const_mul
    (c := S / |probeGap hL σ hG|) (by positivity)
  refine ⟨K, τ, hK, hτ, fun γ₁ γ₂ hγ₁ hγ₂ hb₁ hb₂ a₁ a₂ ε hl₁ hl₂ hε hε1 hdata => ?_⟩
  refine le_trans ?_ (hrate ε hε hε1).2
  have hg0 : 0 < |probeGap hL σ hG| := abs_pos.2 hgap
  change |a₁ - a₂| ≤ S / |probeGap hL σ hG| * F ε ^ (1 / 2 : ℝ)
  rw [div_mul_eq_mul_div, le_div_iff₀ hg0, ← abs_mul, ← Real.sqrt_eq_rpow]
  -- the layer in the max-norm
  have hl₁' : ∀ x, σ ≤ supNorm3 x → γ₁ x = a₁ := fun x hx =>
    hl₁ x (hσR.trans_le (hx.trans (supNorm3_le_norm x)))
  have hl₂' : ∀ x, σ ≤ supNorm3 x → γ₂ x = a₂ := fun x hx =>
    hl₂ x (hσR.trans_le (hx.trans (supNorm3_le_norm x)))
  obtain ⟨-, k, hk⟩ := id hp
  have hpσ : L / 2 ≤ supNorm3 p := hk ▸ abs_le_supNorm3 p k
  have hpσ' : supNorm3 p = L / 2 := by
    obtain ⟨i, hi⟩ := exists_abs_eq_supNorm3 p
    exact le_antisymm (hi ▸ hp.1 i) hpσ
  have hpR : R < ‖p‖ := by linarith [supNorm3_le_norm p]
  have ha₁ : 0 ≤ a₁ ∧ a₁ ≤ C := by
    rw [← hl₁ p hpR]; exact ⟨hc.le.trans (hb₁ p).1, (hb₁ p).2⟩
  have ha₂ : 0 ≤ a₂ ∧ a₂ ≤ C := by
    rw [← hl₂ p hpR]; exact ⟨hc.le.trans (hb₂ p).1, (hb₂ p).2⟩
  set v := fluxDiff hL hc hγ₁ hγ₂ hb₁ hb₂ a₁ a₂ e with hv
  have hvV : ‖h1ValLp L v‖ ^ 2 ≤ V :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_fluxDiff_le hL hc hγ₁ hγ₂ hb₁ hb₂ hC.le ha₁ ha₂ e) 2
  have hvV' : ∫ x, h1c v 0 x ^ 2 ∂(μBox3 L) ≤ V := by
    rw [← h1ValNormSq_eq_h1c]; exact hvV
  have hdisj : Disjoint (tsupport G) (ball p s) := by
    refine Disjoint.mono_left hGs (ball_disjoint_ball ?_)
    have : s₀ ≤ dist q p / 2 := min_le_right _ _
    linarith
  -- the data bound the flux through the output patch
  have hflux : ∀ φ : R3 → ℝ, ∀ hφ : ContDiff ℝ ∞ φ, tsupport φ ⊆ ball p s →
      |h1AnisoBilin L (fun _ => 1) v (embH1 L hL φ (contDiff_one_of_top hφ))| ≤
        ε * E * Real.sqrt (∫ x, Δ φ x ^ 2) := fun φ hφ hs' => by
    have hz : ∀ x, supNorm3 x < σ → φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := fun x hx =>
      notMem_tsupport_iff_eventuallyEq.mp fun h => by
        have := (supNorm3_mem_ball (hs' h)).1
        linarith
    rw [hv, bilin_fluxDiff hL hc hγ₁ hγ₂ hb₁ hb₂ hl₁' hl₂' e _ (by
      filter_upwards [h1c_embH1_ae hL (contDiff_one_of_top hφ)] with x hx hxσ j
      rw [hx.2, gradVec_eq_zero_of_eventuallyEq (hz x hxσ) j])]
    refine (hdata G φ hG hφ
      (vanishesOffPatch_of_tsupport (hGs.trans ((ball_subset_ball (min_le_left _ _)).trans hB₁)))
      (vanishesOffPatch_of_tsupport (hs'.trans ((ball_subset_ball hsr).trans hB₂)))).trans ?_
    calc _ ≤ ε * boxNorm L e * (Real.sqrt (16 * s ^ 4 + 4 * s ^ 2) *
          Real.sqrt (∫ x, Δ φ x ^ 2)) :=
          mul_le_mul_of_nonneg_left (boxNorm_le_laplacian hL hφ hs0 hs')
            (mul_nonneg hε.le (Real.sqrt_nonneg _))
      _ = _ := by rw [hE]; ring
  have hcross := crossing hL hp hs0
    (fluxDiff_zeroTrace hL hc hγ₁ hγ₂ hb₁ hb₂ (a₁ := a₁) (a₂ := a₂) hG hdisj)
    (mul_nonneg hε.le hE0) hflux hvV' (t := t) (ρ := ρ) (N := 80) hρ0
    (by linarith) (by linarith) (by push_cast; linarith) (by norm_num)
  have ht1 : t < 1 := by
    rw [ht, div_lt_one (by positivity)]; linarith
  have hzs : supNorm3 ((1 - t) • p) = L / 2 - s / 8 := by
    rw [supNorm3_smul, abs_of_pos (by linarith), hpσ']; linarith
  have hin : closedBall ((1 - t) • p) ρ ⊆ boxSetND b3 L :=
    closedBall_subset_box (by rw [hzs]; linarith)
  have h0 : ∫ y in closedBall ((1 - t) • p) ρ, h1c v 0 y ^ 2 ≤ δ ε := by
    have e1 : ∫ y in closedBall ((1 - t) • p) ρ, h1c v 0 y ^ 2 =
        ∫ x in closedBall ((1 - t) • p) ρ, (boxSetND b3 L).indicator (h1c v 0) x ^ 2 :=
      setIntegral_congr_fun measurableSet_closedBall fun x hx => by
        simp only [indicator_of_mem (hin hx)]
    rw [e1]
    refine hcross.trans ?_
    have : 2 * V + 2 * (ε * E) ^ 2 ≤ 2 * V + 2 * E ^ 2 := by
      have : ε * E ≤ E := mul_le_of_le_one_left hE0 hε1
      gcongr
    have h1T : 0 ≤ 1 - T₁ := by linarith
    simp only [hδ]
    gcongr
  have hδ0 : 0 ≤ δ ε := by simp only [hδ]; positivity
  have hframe := frame_small hL hσ0 hρ0 (by linarith) (fun φ hφ hφb hφ0 =>
      fluxDiff_harmonic hL hc hγ₁ hγ₂ hb₁ hb₂ hl₁' hl₂' e
        (embH1_mem_H10Box3 hL (contDiff_two_of_top hφ) hφb) (by
          filter_upwards [h1c_embH1_ae hL (contDiff_one_of_top hφ)] with x hx hxσ j
          rw [hx.2, hφ0 x hxσ j])) hvV
    (z := (1 - t) • p) (by constructor <;> rw [hzs] <;> linarith) hδ0 h0 hN'
  -- the jump
  have hjump := jump_mul_probe_le (σ := σ') (a := a) (b₀ := b₀) (b' := b') hL (by linarith) h1 h2
    h3 (by linarith) (continuous_probeCond σ) (β₂ := fun _ => 1) continuous_const (probeCond_bnd σ)
    one_bnd (fun x hx => probeCond_layer (by linarith)) (fun _ _ => rfl) hG
    (fluxDiff_sub_mem hL hc hγ₁ hγ₂ hb₁ hb₂ (a₁ := a₁) (a₂ := a₂) e)
    (fun f hf0 hf => fluxDiff_harmonic hL hc hγ₁ hγ₂ hb₁ hb₂ hl₁' hl₂' e hf0
      (hf.mono fun x hx hxσ => hx (by linarith)))
  refine hjump.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hS0)
  rw [Measure.restrict_restrict_of_subset (frameSet_subset_box (by linarith))]
  exact hframe

/-! ## Log stability -/

theorem localDtNClose_le {L c C : ℝ} {hL : 0 < L} {hc : 0 < c} {A₁ A₂ : AnisoMatR 3}
    {hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)} {hE₁ : IsAnisoElliptic c C A₁}
    {hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)} {hE₂ : IsAnisoElliptic c C A₂}
    {V_D V_N : Set R3} {ε ε' : ℝ} (h : LocalDtNClose hL hc hA₁ hE₁ hA₂ hE₂ V_D V_N ε)
    (hε : ε ≤ ε') : LocalDtNClose hL hc hA₁ hE₁ hA₂ hE₂ V_D V_N ε' :=
  fun g h' hg hh hgD hhN => (h g h' hg hh hgD hhN).trans (by
    have h1 : 0 ≤ boxNorm L (embH1 L hL g (contDiff_one_of_top hg)) := Real.sqrt_nonneg _
    have h2 : 0 ≤ boxNorm L (embH1 L hL h' (contDiff_one_of_top hh)) := Real.sqrt_nonneg _
    gcongr)

/-- **Log stability from two separate patches with a layer of unknown conductivity (AH106a, fifth
rung).** The input lives on `V_D`, the output on `V_N`: any two open sets that meet the boundary
of the box, as small as one likes, possibly disjoint and on different faces. Off `X ⊆ B̄(0, R)`,
`2R < L`, each conductivity is constant, but the constant is not known and may differ between the
two. There are `K` and `ε₀ > 0`, depending only on the patches, the box and the class, such that
`ε`-close data, `ε < ε₀`, give at every point `x`

`|γ₁ x - γ₂ x| ≤ K (log (1/ε))^{-2κ/5}`, `κ = 2α/(2α+3)`. -/
theorem disjoint_unknown_layer_log_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) (hM₁ : 0 ≤ M₁)
    (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) {V_D V_N : Set R3} (hVD : IsOpen V_D)
    (hVN : IsOpen V_N) (hD : ∃ p ∈ V_D, IsBoxBdryPoint L p)
    (hN : ∃ p ∈ V_N, IsBoxBdryPoint L p) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ (γ₁ γ₂ : R3 → ℝ)
      (h₁ : UnknownLayerClass X L c_min C_max M₁ M α S_H γ₁)
      (h₂ : UnknownLayerClass X L c_min C_max M₁ M α S_H γ₂) (ε : ℝ), 0 < ε → ε < ε₀ →
      LocalDtNClose hL hc_min (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N ε →
      ∀ x, |γ₁ x - γ₂ x| ≤ K * Real.log (1 / ε) ^ (-(2 / 5 * (2 * α / (2 * α + 3)))) := by
  have hC : 0 < C_max := hc_min.trans_le hc_le
  have hcC' : c_min / C_max ≤ C_max / c_min :=
    (div_le_one_of_le₀ hc_le hC.le).trans ((one_le_div hc_min).2 hc_le)
  obtain ⟨J, σ, hJ, hσ, hjump⟩ := layer_constant_abs_sub_le hL hc_min hc_le hRL hVD hVN hD hN
  obtain ⟨p, -, hp⟩ := id hN
  obtain ⟨K, ε₁, hK, hε₁, hε₁1, H⟩ := any_face_patch_sup_log_stability_3D hX hR hXsub hRL hL
    (div_pos hc_min hC) hcC' (div_nonneg hM₁ hc_min.le) hM hα hSH hVD hVN hD hN
  set κ := 2 / 5 * (2 * α / (2 * α + 3)) with hκ_def
  have hκ : 0 < κ := by positivity
  -- one power that serves both the data and the jump
  set τ := min σ 1 with hτ_def
  have hτ : 0 < τ := lt_min hσ one_pos
  set T := (1 / c_min + C_max ^ 2 / c_min ^ 3) * (J + 1) with hT_def
  have hT : 0 < T := by positivity
  obtain ⟨ε₂, hε₂, hlog⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_log_inv_ge hT hτ)
  have hε₂ : 0 < ε₂ := hε₂
  refine ⟨C_max * (K * (τ / 2) ^ (-κ)) + C_max / c_min * ((J + 1) * (κ ^ κ * τ ^ (-κ))),
    min ε₂ (min ((ε₁ / T) ^ (1 / τ)) 1),
    by positivity, lt_min hε₂ (lt_min (by positivity) one_pos),
    (min_le_right _ _).trans (min_le_right _ _), fun γ₁ γ₂ h₁ h₂ ε hε hlt hdata x => ?_⟩
  have l2 : ε < ε₂ := hlt.trans_le (min_le_left _ _)
  have l3 : ε < 1 := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hετ : 0 < ε ^ τ := by positivity
  have l1 : T * ε ^ τ < ε₁ := by
    have h := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h' := Real.rpow_lt_rpow hε.le h hτ
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hτ.ne', Real.rpow_one,
      lt_div_iff₀ hT] at h'
    linarith
  have hpX : ∀ y, R < ‖y‖ → y ∉ X := fun y hy h =>
    absurd (mem_closedBall_zero_iff.1 (hXsub h)) (not_le.2 hy)
  have hpR : R < ‖p‖ := by
    obtain ⟨-, k, hk⟩ := hp
    have h2 := PiLp.norm_apply_le p k
    rw [Real.norm_eq_abs, hk] at h2
    linarith
  obtain ⟨a₁, ha₁⟩ := h₁.layer
  obtain ⟨a₂, ha₂⟩ := h₂.layer
  have b₁ : c_min ≤ a₁ ∧ a₁ ≤ C_max := eq_layer ha₁ (hpX p hpR) ▸ h₁.bnd p
  have b₂ : c_min ≤ a₂ ∧ a₂ ≤ C_max := eq_layer ha₂ (hpX p hpR) ▸ h₂.bnd p
  -- the layer constants, and the data at the common scale `ε' = (J + 1) ε^τ`
  have ha : |a₁ - a₂| ≤ (J + 1) * ε ^ τ := by
    refine (hjump γ₁ γ₂ h₁.contDiff.continuous h₂.contDiff.continuous h₁.bnd h₂.bnd a₁ a₂ ε
      (fun y hy => eq_layer ha₁ (hpX y hy)) (fun y hy => eq_layer ha₂ (hpX y hy)) hε l3.le
      hdata).trans ?_
    have := Real.rpow_le_rpow_of_exponent_ge hε l3.le (min_le_left σ 1)
    exact mul_le_mul (by linarith) this (by positivity) (by positivity)
  have hεε : ε ≤ (J + 1) * ε ^ τ := by
    have h := Real.rpow_le_rpow_of_exponent_ge hε l3.le (min_le_right σ 1)
    rw [Real.rpow_one] at h
    change ε ≤ ε ^ τ at h
    nlinarith
  have m₁ := h₁.div_mem hc_min hM₁ ha₁ b₁
  have m₂ := h₂.div_mem hc_min hM₁ ha₂ b₂
  have hx : |γ₁ x / a₁ - γ₂ x / a₂| ≤ K * Real.log (1 / (T * ε ^ τ)) ^ (-κ) := by
    refine H _ _ m₁ m₂ (T * ε ^ τ) (by positivity) l1 ?_ x
    rw [hT_def, mul_assoc]
    exact localDtNClose_div hL hc_min hc_le h₁.contDiff.continuous h₂.contDiff.continuous
      h₁.bnd h₂.bnd (hε.le.trans hεε) (localDtNClose_le hdata hεε) b₁.1 b₂.1 ha
      (div_pos hc_min hC) m₁.contDiff.continuous m₂.contDiff.continuous m₁.bnd m₂.bnd
  -- the logarithms
  have hl : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε l3)
  have hl2 : τ / 2 * Real.log (1 / ε) ≤ Real.log (1 / (T * ε ^ τ)) :=
    hlog (show ε ∈ Ioo 0 ε₂ from ⟨hε, l2⟩)
  have hx' : |γ₁ x / a₁ - γ₂ x / a₂| ≤ K * (τ / 2) ^ (-κ) * Real.log (1 / ε) ^ (-κ) := by
    refine hx.trans ?_
    rw [mul_assoc K, ← Real.mul_rpow (by positivity) hl.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hl2 (by linarith)) hK.le
  have hεl : ε ^ τ ≤ κ ^ κ * τ ^ (-κ) * Real.log (1 / ε) ^ (-κ) := by
    have h := le_mul_log_rpow hετ (Real.rpow_lt_one hε.le l3 hτ) hκ
    have e1 : Real.log (1 / ε ^ τ) = τ * Real.log (1 / ε) := by
      rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_rpow hε]; ring
    rwa [e1, Real.mul_rpow hτ.le hl.le, ← mul_assoc] at h
  have p₁ : 0 < a₁ := hc_min.trans_le b₁.1
  have p₂ : 0 < a₂ := hc_min.trans_le b₂.1
  have e : γ₁ x - γ₂ x = a₁ * (γ₁ x / a₁ - γ₂ x / a₂) + γ₂ x / a₂ * (a₁ - a₂) := by
    field_simp; ring
  rw [e]
  have hq : |γ₂ x / a₂| ≤ C_max / c_min := by
    rw [abs_of_pos (div_pos (hc_min.trans_le (h₂.bnd x).1) p₂)]; exact (m₂.bnd x).2
  have hJ1 : 0 ≤ J + 1 := by linarith
  calc _ ≤ |a₁ * (γ₁ x / a₁ - γ₂ x / a₂)| + |γ₂ x / a₂ * (a₁ - a₂)| := abs_add_le _ _
    _ ≤ C_max * (K * (τ / 2) ^ (-κ) * Real.log (1 / ε) ^ (-κ)) +
        C_max / c_min * ((J + 1) * (κ ^ κ * τ ^ (-κ) * Real.log (1 / ε) ^ (-κ))) := by
        rw [abs_mul, abs_mul, abs_of_pos p₁]
        exact add_le_add (mul_le_mul b₁.2 hx' (abs_nonneg _) hC.le)
          (mul_le_mul hq (ha.trans (mul_le_mul_of_nonneg_left hεl hJ1)) (abs_nonneg _)
            (by positivity))
    _ = _ := by ring

/-- Two disjoint discs on any faces are the model case. -/
theorem disjoint_discs_unknown_layer_log_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) (hM₁ : 0 ≤ M₁)
    (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) {p q : R3} {s : ℝ} (hs : 0 < s)
    (hp : IsBoxBdryPoint L p) (hq : IsBoxBdryPoint L q) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ (γ₁ γ₂ : R3 → ℝ)
      (h₁ : UnknownLayerClass X L c_min C_max M₁ M α S_H γ₁)
      (h₂ : UnknownLayerClass X L c_min C_max M₁ M α S_H γ₂) (ε : ℝ), 0 < ε → ε < ε₀ →
      LocalDtNClose hL hc_min (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) (ball p s) (ball q s) ε →
      ∀ x, |γ₁ x - γ₂ x| ≤ K * Real.log (1 / ε) ^ (-(2 / 5 * (2 * α / (2 * α + 3)))) :=
  disjoint_unknown_layer_log_stability_3D hX hR hXsub hRL hL hc_min hc_le hM₁ hM hα hSH
    isOpen_ball isOpen_ball ⟨p, mem_ball_self hs, hp⟩ ⟨q, mem_ball_self hs, hq⟩

/-- With exact data the conductivities agree everywhere, the layer included. -/
theorem disjoint_unknown_layer_eq_3D {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) (hM₁ : 0 ≤ M₁)
    (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) {V_D V_N : Set R3} (hVD : IsOpen V_D)
    (hVN : IsOpen V_N) (hD : ∃ p ∈ V_D, IsBoxBdryPoint L p)
    (hN : ∃ p ∈ V_N, IsBoxBdryPoint L p) {γ₁ γ₂ : R3 → ℝ}
    (h₁ : UnknownLayerClass X L c_min C_max M₁ M α S_H γ₁)
    (h₂ : UnknownLayerClass X L c_min C_max M₁ M α S_H γ₂)
    (hdata : LocalDtNClose hL hc_min (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N 0) : γ₁ = γ₂ := by
  obtain ⟨K, ε₀, hK, hε₀, -, H⟩ := disjoint_unknown_layer_log_stability_3D hX hR hXsub hRL
    hL hc_min hc_le hM₁ hM hα hSH hVD hVN hD hN
  funext x
  have hκ : 0 < 2 / 5 * (2 * α / (2 * α + 3)) := by positivity
  have hlim : Tendsto (fun ε : ℝ => K * Real.log (1 / ε) ^ (-(2 / 5 * (2 * α / (2 * α + 3)))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hκ).comp tendsto_log_inv).const_mul K
  have h0 : |γ₁ x - γ₂ x| ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    refine H γ₁ γ₂ h₁ h₂ ε hε.1 hε.2 (fun g h hg hh hgV hhV => ?_) x
    refine (hdata g h hg hh hgV hhV).trans ?_
    rw [zero_mul, zero_mul]
    exact mul_nonneg (mul_nonneg hε.1.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _)))

end MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D
