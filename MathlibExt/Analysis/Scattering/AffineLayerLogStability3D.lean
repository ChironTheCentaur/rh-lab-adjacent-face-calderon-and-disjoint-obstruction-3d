/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D
public import MathlibExt.Analysis.Scattering.AffineLayerFullData3D

/-!
# Log stability from two tiny patches when `√γ` is an unknown affine function near the boundary

This is the eighth rung of AH106a. In rungs 1 to 5 the conductivity is constant near the boundary.
Here `√γ = a + l · x` there, with unknown coefficients, as in the seventh rung. That rung gave all
boundary data; this file gives the bound on `γ₁ - γ₂` in the whole box.

## Results

* `affine_layer_log_stability_3D`: let `γ₁`, `γ₂` belong to `AffineAprioriClass`: `C²`, values in
  `[c, C]`, a `β`-Hölder gradient on the closed box, `√γ` affine in the box off `B̄(0, R)`,
  `2R < L`, and a sup bound and an `H^α` bound on the potential `Δ√γ/√γ` in `B̄(0, R)`. If the data
  for inputs on `V_D` and outputs on `V_N` agree up to `ε < ε₀`, where the two open sets share a
  boundary point, then `|γ₁ x - γ₂ x| ≤ K (log (1/ε))^{-2κ/5}`, `κ = 2α/(2α+3)`, at every point `x`
  of the closed box. `K` and `ε₀` depend only on the patches and on the class.
* `eq_of_overlapping_patches`: exact data on the patches give `γ₁ = γ₂` in the closed box.
* `affineAprioriClass_witness`: the class contains `√γ = 4L + x₀`.

## Route

The full-data theorem of this library asks for `γ = 1` near the boundary, which fails here.

1. *Extension* (`extCond`). Outside the box `√γ` is continued by its affine function, which is then
   brought to `1` by a cutoff. The width of the collar is chosen so that the affine function stays
   positive there (`ell_mem`). The result is `C²`, equals `γ` in the box, and equals `1` near the
   boundary of a larger box.
2. *Its a priori class* (`exists_aprioriClass`). The new part of the potential is a smooth function
   of `x` and of the coefficients, which stay in a compact set, so all its bounds are uniform
   (`exists_sobolev_bound`).
3. *Data on the larger box* (`abs_dtnGap_le_of_smaller_box`). By Alessandrini's identity the gap of
   the data on the larger box is an integral over the box, which is the gap of the data on the box
   for the restricted solutions, plus an integral outside it, where the two extensions are as close
   as their affine functions. The seventh rung bounds the first, the sixth rung the second.
4. The full-data theorem on the larger box and the pointwise bound of the third rung.

## What is not claimed

* The two patches must share a boundary point; disjoint patches are not treated here.
* `K` and `ε₀` are not computed.
* No novelty is claimed.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AffineLayerLogStability3D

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
open MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D hiding abs_pairing_le
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D hiding b3
open MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D
open MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D

open MathlibExt.Analysis.Scattering.AffineLayerFullData3D

/-! ## Two boxes -/

section TwoBoxes

variable {L L' : ℝ}

theorem box_mono (h : L ≤ L') : boxSetND b3 L ⊆ boxSetND b3 L' := fun x hx => by
  rw [mem_box_coord] at hx ⊢
  exact fun k => ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩

theorem μBox3_mono (h : L ≤ L') : μBox3 L ≤ μBox3 L' :=
  Measure.restrict_mono (box_mono h) le_rfl

theorem norm_embH1_mono (hL : 0 < L) (hL' : 0 < L') (h : L ≤ L') {f : R3 → ℝ}
    (hf : ContDiff ℝ 1 f) : ‖embH1 L hL f hf‖ ≤ ‖embH1 L' hL' f hf‖ := by
  have key : ∀ (l : ℝ) (hl : 0 < l), ‖embH1 l hl f hf‖ ^ 2 =
      ∫ x, (f x ^ 2 + ∑ j : Fin 3, gradVec f x j ^ 2) ∂(μBox3 l) := fun l hl => by
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [h1c_embH1_ae hl hf] with x hx
    simp only [hx.1, hx.2]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [key, key]
  refine integral_mono_measure (μBox3_mono h) (ae_of_all _ fun x => ?_) ?_
  · exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  · refine (integrable_norm_sq (embH1 L' hL' f hf)).congr ?_
    filter_upwards [h1c_embH1_ae hL' hf] with x hx
    simp only [hx.1, hx.2]

theorem integral_h1c_sq_le (u : H1Box3 L) (k : Fin 4) :
    ∫ x, h1c u k x ^ 2 ∂(μBox3 L) ≤ ‖u‖ ^ 2 := by
  rw [h1_norm_sq_eq, h1ValNormSq_eq_h1c]
  have h1 : 0 ≤ ∫ x, h1c u 0 x ^ 2 ∂(μBox3 L) := integral_nonneg fun x => sq_nonneg _
  have h2 : 0 ≤ h1GradNormSq L u := sq_nonneg _
  refine Fin.cases ?_ (fun j => ?_) k
  · linarith
  · linarith [integral_h1c_succ_sq_le L u j]

/-- **Restriction to a smaller box** of an `H¹` limit of `C²` functions. -/
theorem exists_restrict (hL : 0 < L) (hL' : 0 < L') (hLL : L ≤ L') {U : H1Box3 L'}
    {f : ℕ → R3 → ℝ} (hf : ∀ n, ContDiff ℝ 1 (f n))
    (hU : Tendsto (fun n => embH1 L' hL' (f n) (hf n)) atTop (𝓝 U)) :
    ∃ V : H1Box3 L, (∀ᵐ x ∂(μBox3 L), ∀ k : Fin 4, h1c V k x = h1c U k x) ∧ ‖V‖ ≤ ‖U‖ ∧
      Tendsto (fun n => embH1 L hL (f n) (hf n)) atTop (𝓝 V) := by
  have hC : CauchySeq fun n => embH1 L hL (f n) (hf n) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hU.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [dist_eq_norm, dist_eq_norm, ← embH1_sub hL (hf m) (hf n), ← embH1_sub hL' (hf m) (hf n)]
    exact norm_embH1_mono hL hL' hLL _
  obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨V, ae_all_iff.2 fun k => ?_, le_of_tendsto_of_tendsto' hV.norm hU.norm fun n =>
    norm_embH1_mono hL hL' hLL _, hV⟩
  have mU : MemLp (h1c U k) 2 (μBox3 L) := (memLp_h1c L' U k).mono_measure (μBox3_mono hLL)
  have hI : Integrable (fun x => (h1c V k x - h1c U k x) ^ 2) (μBox3 L) :=
    integrable_sq_of_memLp ((memLp_h1c L V k).sub mU)
  have hle : ∀ n, ∫ x, (h1c V k x - h1c U k x) ^ 2 ∂(μBox3 L) ≤
      2 * ‖V - embH1 L hL (f n) (hf n)‖ ^ 2 + 2 * ‖U - embH1 L' hL' (f n) (hf n)‖ ^ 2 := fun n => by
    set F := embH1 L hL (f n) (hf n) with hF
    set F' := embH1 L' hL' (f n) (hf n) with hF'
    have i1 := integrable_sq_of_memLp (memLp_h1c L (V - F) k)
    have i2' := integrable_sq_of_memLp (memLp_h1c L' (U - F') k)
    have i2 := i2'.mono_measure (μBox3_mono hLL)
    have e2 : ∫ x, h1c (U - F') k x ^ 2 ∂(μBox3 L) ≤ ∫ x, h1c (U - F') k x ^ 2 ∂(μBox3 L') :=
      integral_mono_measure (μBox3_mono hLL) (ae_of_all _ fun x => sq_nonneg _) i2'
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (integral_h1c_sq_le (V - F) k)
      zero_le_two) (mul_le_mul_of_nonneg_left (e2.trans (integral_h1c_sq_le (U - F') k))
      zero_le_two))
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
    refine integral_mono_ae hI ((i1.const_mul 2).add (i2.const_mul 2)) ?_
    filter_upwards [h1c_sub_ae L V F, ae_mono (μBox3_mono hLL) (h1c_sub_ae L' U F'),
      h1c_embH1_ae hL (hf n), ae_mono (μBox3_mono hLL) (h1c_embH1_ae hL' (hf n))]
      with x h1 h2 h3 h4
    have e : h1c F k x = h1c F' k x := by
      refine Fin.cases ?_ (fun j => ?_) k
      · rw [hF, hF', h3.1, h4.1]
      · rw [hF, hF', h3.2, h4.2]
    rw [h1, h2, e]
    nlinarith [sq_nonneg (h1c V k x - h1c F' k x + (h1c U k x - h1c F' k x))]
  have hlim : Tendsto (fun n => 2 * ‖V - embH1 L hL (f n) (hf n)‖ ^ 2 +
      2 * ‖U - embH1 L' hL' (f n) (hf n)‖ ^ 2) atTop (𝓝 0) := by
    have t1 := ((tendsto_const_nhds (x := V)).sub hV).norm.pow 2
    have t2 := ((tendsto_const_nhds (x := U)).sub hU).norm.pow 2
    have := (t1.const_mul 2).add (t2.const_mul 2)
    simpa using this
  have h0 : ∫ x, (h1c V k x - h1c U k x) ^ 2 ∂(μBox3 L) = 0 :=
    le_antisymm (ge_of_tendsto' hlim hle) (integral_nonneg fun x => sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hI).1 h0] with x hx
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)

/-- A solution with `C²` input is an `H¹` limit of `C²` functions. -/
theorem exists_seq_lift {c C : ℝ} (hL : 0 < L) (hc : 0 < c) {γ : R3 → ℝ} (hγ : Continuous γ)
    (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) {g : R3 → ℝ} (hg : ContDiff ℝ 1 g) (hg2 : ContDiff ℝ 2 g) :
    ∃ (f : ℕ → R3 → ℝ) (hf : ∀ n, ContDiff ℝ 1 (f n)), (∀ n, ContDiff ℝ 2 (f n)) ∧
      Tendsto (fun n => embH1 L hL (f n) (hf n)) atTop
        (𝓝 (weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
          (embH1 L hL g hg))) := by
  have h := weakAnisoDirichletLift_sub_mem hL hc (continuous_isoMat3 hγ)
    (isAnisoElliptic_isoMat3 hb) (embH1 L hL g hg)
  set U := weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
    (embH1 L hL g hg)
  have h' : U - embH1 L hL g hg ∈ closure (h10Pre L hL : Set (H1Box3 L)) := h
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 h'
  choose e he hb' hwe using hw
  refine ⟨fun n => e n + g, fun n => ((he n).of_le (by norm_num)).add hg,
    fun n => (he n).add hg2, ?_⟩
  have := hlim.add_const (embH1 L hL g hg)
  rw [sub_add_cancel] at this
  refine this.congr fun n => ?_
  rw [hwe n, ← embH1_add]

/-- **The restriction of a solution is a solution.** -/
theorem harmonic_restrict {c C : ℝ} (hL : 0 < L) (hL' : 0 < L') (hLL : L < L') (hc : 0 < c)
    {γ γ' : R3 → ℝ} (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C)
    (heq : ∀ x ∈ boxSetND b3 L, γ' x = γ x) {U : H1Box3 L'} {V : H1Box3 L}
    (hVU : ∀ᵐ x ∂(μBox3 L), ∀ k : Fin 4, h1c V k x = h1c U k x)
    (hU : ∀ e ∈ H10Box3 L' hL', h1AnisoBilin L' (isoMat3 γ') U e = 0) :
    ∀ e ∈ H10Box3 L hL, h1AnisoBilin L (isoMat3 γ) V e = 0 := by
  refine H10Box3_closed_prop hL (isClosed_eq (continuous_h1AnisoBilin_right hc
    (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) V) continuous_const) fun e he hbd => ?_
  have hC : 0 < C := hc.trans_le ((hb 0).1.trans (hb 0).2)
  have key : ∀ ε : ℝ, 0 < ε → |h1AnisoBilin L (isoMat3 γ) V
      (embH1 L hL e (he.of_le (by norm_num)))| ≤ C * √(h1GradNormSq L V) * √ε := fun ε hε => by
    obtain ⟨w, hw, hw0, hwg, hwe⟩ :=
      UnconditionalRoughCalderon3D.exists_compact_box_approx_H1 hL he hbd hε
    have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
    have he1 : ContDiff ℝ 1 e := he.of_le (by norm_num)
    have z : h1AnisoBilin L (isoMat3 γ) V (embH1 L hL w hw1) = 0 := by
      have hwb : VanishesBoxBdryR L' w := fun j y _ => by
        constructor
        · refine hw0 _ fun hx => ?_
          have := (hx j).2
          rw [boxPoint_inner_same] at this
          linarith
        · refine hw0 _ fun hx => ?_
          have := (hx j).1
          rw [boxPoint_inner_same] at this
          linarith
      rw [← hU _ (embH1_mem_H10Box3 hL' hw hwb), bilin_iso_eq, bilin_iso_eq]
      rw [← integral_indicator (measurableSet_boxSetND b3 L),
        ← integral_indicator (measurableSet_boxSetND b3 L')]
      refine integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' (measurableSet_boxSetND b3 L)).1 hVU,
        (ae_restrict_iff' (measurableSet_boxSetND b3 L)).1 (h1c_embH1_ae hL hw1),
        (ae_restrict_iff' (measurableSet_boxSetND b3 L')).1 (h1c_embH1_ae hL' hw1)]
        with x h1 h2 h3
      by_cases hx : x ∈ boxSetND b3 L
      · have hx' := box_mono hLL.le hx
        rw [indicator_of_mem hx, indicator_of_mem hx', heq x hx]
        simp only [h1 hx, (h2 hx).2, (h3 hx').2]
      · rw [indicator_of_notMem hx]
        by_cases hx' : x ∈ boxSetND b3 L'
        · rw [indicator_of_mem hx']
          simp only [(h3 hx').2, hwg x hx, mul_zero, Finset.sum_const_zero]
        · rw [indicator_of_notMem hx']
    have e1 : h1AnisoBilin L (isoMat3 γ) V (embH1 L hL e he1) =
        -h1AnisoBilin L (isoMat3 γ) V (embH1 L hL (w - e) (hw1.sub he1)) := by
      rw [embH1_sub hL hw1 he1, h1AnisoBilin_sub_right hc (continuous_isoMat3 hγ)
        (isAnisoElliptic_isoMat3 hb), z]
      ring
    rw [e1, abs_neg]
    refine (abs_h1AnisoBilin_le hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    rw [h1GradNormSq_embH1]
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_))) hwe
    refine Finset.sum_congr rfl fun i _ => ?_
    have : gradVec (w - e) x i = gradVec w x i - gradVec e x i := by
      change fderiv ℝ (w - e) x _ = fderiv ℝ w x _ - fderiv ℝ e x _
      rw [fderiv_sub (hw1.differentiable one_ne_zero x) (he1.differentiable one_ne_zero x)]
      rfl
    rw [this]
  have hlim : Tendsto (fun ε : ℝ => C * √(h1GradNormSq L V) * √ε) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto 0).const_mul (C * √(h1GradNormSq L V)))
    rw [Real.sqrt_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine abs_nonpos_iff.1 (ge_of_tendsto hlim ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact key ε hε

end TwoBoxes

/-! ## The data on the larger box -/

section Transfer

variable {L L' c C c' C' : ℝ}

/-- Bound of the solution by its input, in `H¹`. -/
def liftConst (L c C : ℝ) : ℝ := 1 + L * (1 + C / c) + C / c

theorem norm_lift_le (hL : 0 < L) (hc : 0 < c) {γ : R3 → ℝ} (hγ : Continuous γ)
    (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) (g : H1Box3 L) :
    ‖weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) g‖ ≤
      liftConst L c C * ‖g‖ := by
  have hC : 0 < C := hc.trans_le ((hb 0).1.trans (hb 0).2)
  have h1 := weakAnisoDirichletLift_val_le hL hc (continuous_isoMat3 hγ)
    (isAnisoElliptic_isoMat3 hb) g
  have h2 := weakAnisoDirichletLift_grad_le hL hc (continuous_isoMat3 hγ)
    (isAnisoElliptic_isoMat3 hb) g
  set u := weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) g
  have h3 := sqrt_val_le_norm g
  have h4 := sqrt_grad_le_norm g
  have h5 : ‖u‖ ≤ √(h1ValNormSq L u) + √(h1GradNormSq L u) := by
    have e1 : √(h1ValNormSq L u) ^ 2 = h1ValNormSq L u := Real.sq_sqrt (sq_nonneg _)
    have e2 : √(h1GradNormSq L u) ^ 2 = h1GradNormSq L u := Real.sq_sqrt (sq_nonneg _)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [h1_norm_sq_eq]
    nlinarith [Real.sqrt_nonneg (h1ValNormSq L u), Real.sqrt_nonneg (h1GradNormSq L u),
      mul_nonneg (Real.sqrt_nonneg (h1ValNormSq L u)) (Real.sqrt_nonneg (h1GradNormSq L u))]
  have h6 : L * (1 + C / c) * √(h1GradNormSq L g) ≤ L * (1 + C / c) * ‖g‖ :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h7 : C / c * √(h1GradNormSq L g) ≤ C / c * ‖g‖ :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  unfold liftConst
  linarith

theorem continuous_dtnGap_right (hL : 0 < L) (hc : 0 < c) {γ₁ γ₂ : R3 → ℝ}
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
    (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) (g : H1Box3 L) :
    Continuous fun h => dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ g h :=
  (continuous_h1AnisoBilin_right hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁) _).sub
    (continuous_h1AnisoBilin_right hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) _)

/-- A bound of the data for `C²` functions extends to `H¹` limits of `C²` functions. -/
theorem abs_dtnGap_le_of_limit (hL : 0 < L) (hc : 0 < c) {γ₁ γ₂ : R3 → ℝ}
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
    (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) {B : ℝ}
    (H : ∀ (g h : R3 → ℝ) (_ : ContDiff ℝ 2 g) (_ : ContDiff ℝ 2 h) (hg : ContDiff ℝ 1 g)
      (hh : ContDiff ℝ 1 h), |dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ (embH1 L hL g hg) (embH1 L hL h hh)| ≤
        B * (‖embH1 L hL g hg‖ * ‖embH1 L hL h hh‖))
    {V W : H1Box3 L} {f e : ℕ → R3 → ℝ} (hf : ∀ n, ContDiff ℝ 1 (f n))
    (hf2 : ∀ n, ContDiff ℝ 2 (f n)) (he : ∀ n, ContDiff ℝ 1 (e n))
    (he2 : ∀ n, ContDiff ℝ 2 (e n))
    (hV : Tendsto (fun n => embH1 L hL (f n) (hf n)) atTop (𝓝 V))
    (hW : Tendsto (fun n => embH1 L hL (e n) (he n)) atTop (𝓝 W)) :
    |dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ V W| ≤ B * (‖V‖ * ‖W‖) := by
  have h1 : ∀ n, |dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ V (embH1 L hL (e n) (he n))| ≤
      B * (‖V‖ * ‖embH1 L hL (e n) (he n)‖) := fun n => by
    rw [dtnGap_symm]
    refine le_of_tendsto_of_tendsto'
      (((continuous_dtnGap_right hL hc hγ₁ hγ₂ hb₁ hb₂ _).tendsto V).comp hV).abs
      ((hV.norm.mul_const _).const_mul B) fun k => ?_
    rw [Function.comp_apply, dtnGap_symm]
    exact H _ _ (hf2 k) (he2 n) _ _
  exact le_of_tendsto_of_tendsto'
    (((continuous_dtnGap_right hL hc hγ₁ hγ₂ hb₁ hb₂ V).tendsto W).comp hW).abs
    ((hW.norm.const_mul _).const_mul B) h1

/-- The integral identity: the gap of the data is an integral of `γ₁ - γ₂`. -/
theorem dtnGap_eq_integral (hL : 0 < L) (hc : 0 < c) {γ₁ γ₂ : R3 → ℝ}
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
    (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) (g h : H1Box3 L) :
    dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ g h = ∫ x, (γ₁ x - γ₂ x) * ∑ j : Fin 3,
      h1c (weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁) g)
        j.succ x *
      h1c (weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) h)
        j.succ x ∂(μBox3 L) := by
  unfold dtnGap
  rw [weak_aniso_alessandrini_H1]
  have e : (fun x => isoMat3 γ₁ x - isoMat3 γ₂ x) = isoMat3 fun x => γ₁ x - γ₂ x := by
    funext x; simp only [isoMat3, sub_smul]
  rw [e, bilin_iso_eq]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [mul_comm]

/-- **The data on the larger box.** The conductivities `γ'` on the box `Q'` extend `γ` on `Q`, and
the two extensions are `η`-close off `Q`. Then the gap of the data on `Q'` is controlled by the gap
of the data on `Q` and by `η`. -/
theorem abs_dtnGap_le_of_smaller_box (hL : 0 < L) (hL' : 0 < L') (hLL : L < L') (hc : 0 < c)
    (hc' : 0 < c') {γ₁ γ₂ γ₁' γ₂' : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hγ₁' : Continuous γ₁') (hγ₂' : Continuous γ₂') (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
    (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) (hb₁' : ∀ x, c' ≤ γ₁' x ∧ γ₁' x ≤ C')
    (hb₂' : ∀ x, c' ≤ γ₂' x ∧ γ₂' x ≤ C') (heq₁ : ∀ x ∈ boxSetND b3 L, γ₁' x = γ₁ x)
    (heq₂ : ∀ x ∈ boxSetND b3 L, γ₂' x = γ₂ x) {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hout : ∀ x ∉ boxSetND b3 L, |γ₁' x - γ₂' x| ≤ η)
    (H : ∀ (g h : R3 → ℝ) (_ : ContDiff ℝ 2 g) (_ : ContDiff ℝ 2 h) (hg : ContDiff ℝ 1 g)
      (hh : ContDiff ℝ 1 h), |dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ (embH1 L hL g hg) (embH1 L hL h hh)| ≤
        B * (‖embH1 L hL g hg‖ * ‖embH1 L hL h hh‖))
    {g h : R3 → ℝ} (hg2 : ContDiff ℝ 2 g) (hh2 : ContDiff ℝ 2 h) (hg : ContDiff ℝ 1 g)
    (hh : ContDiff ℝ 1 h) :
    |dtnGap hL' hc' hγ₁' hγ₂' hb₁' hb₂' (embH1 L' hL' g hg) (embH1 L' hL' h hh)| ≤
      (B + 3 * η) * liftConst L' c' C' ^ 2 * (‖embH1 L' hL' g hg‖ * ‖embH1 L' hL' h hh‖) := by
  have hC' : 0 < C' := hc'.trans_le ((hb₁' 0).1.trans (hb₁' 0).2)
  obtain ⟨f, hf, hf2, hfU⟩ := exists_seq_lift hL' hc' hγ₁' hb₁' hg hg2
  obtain ⟨e, he, he2, heU⟩ := exists_seq_lift hL' hc' hγ₂' hb₂' hh hh2
  rw [dtnGap_eq_integral]
  have nU := norm_lift_le hL' hc' hγ₁' hb₁' (embH1 L' hL' g hg)
  have nW := norm_lift_le hL' hc' hγ₂' hb₂' (embH1 L' hL' h hh)
  have sU := weakAnisoDirichletLift_harmonic hL' hc' (continuous_isoMat3 hγ₁')
    (isAnisoElliptic_isoMat3 hb₁') (embH1 L' hL' g hg)
  have sW := weakAnisoDirichletLift_harmonic hL' hc' (continuous_isoMat3 hγ₂')
    (isAnisoElliptic_isoMat3 hb₂') (embH1 L' hL' h hh)
  set U := weakAnisoDirichletLift hL' hc' (continuous_isoMat3 hγ₁')
    (isAnisoElliptic_isoMat3 hb₁') (embH1 L' hL' g hg)
  set W := weakAnisoDirichletLift hL' hc' (continuous_isoMat3 hγ₂')
    (isAnisoElliptic_isoMat3 hb₂') (embH1 L' hL' h hh)
  obtain ⟨V₁, hV₁, hn₁, hl₁⟩ := exists_restrict hL hL' hLL.le hf hfU
  obtain ⟨V₂, hV₂, hn₂, hl₂⟩ := exists_restrict hL hL' hLL.le he heU
  have u₁ := weakAnisoDirichletLift_unique hL hc (continuous_isoMat3 hγ₁)
    (isAnisoElliptic_isoMat3 hb₁) (g := V₁) (u := V₁) (by rw [sub_self]; exact zero_mem _)
    (harmonic_restrict hL hL' hLL hc hγ₁ hb₁ heq₁ hV₁ sU)
  have u₂ := weakAnisoDirichletLift_unique hL hc (continuous_isoMat3 hγ₂)
    (isAnisoElliptic_isoMat3 hb₂) (g := V₂) (u := V₂) (by rw [sub_self]; exact zero_mem _)
    (harmonic_restrict hL hL' hLL hc hγ₂ hb₂ heq₂ hV₂ sW)
  have hin := abs_dtnGap_le_of_limit hL hc hγ₁ hγ₂ hb₁ hb₂ H hf hf2 he he2 hl₁ hl₂
  rw [dtnGap_eq_integral, ← u₁, ← u₂] at hin
  set F : R3 → ℝ := fun x => (γ₁' x - γ₂' x) * ∑ j : Fin 3, h1c U j.succ x * h1c W j.succ x
  have hFi : Integrable F (μBox3 L') := by
    have i1 : ∀ (γ : R3 → ℝ) (_ : Continuous γ) (_ : ∀ x, c' ≤ γ x ∧ γ x ≤ C'),
        Integrable (fun x => γ x * ∑ j : Fin 3, h1c U j.succ x * h1c W j.succ x) (μBox3 L') :=
      fun γ hγ hb => (integrable_gradDot L' U W).bdd_mul hγ.aestronglyMeasurable (c := C')
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_pos (hc'.trans_le (hb x).1)]; exact (hb x).2)
    refine ((i1 γ₁' hγ₁' hb₁').sub (i1 γ₂' hγ₂' hb₂')).congr (ae_of_all _ fun x => ?_)
    simp only [F, Pi.sub_apply]; ring
  have hFi' : IntegrableOn F (boxSetND b3 L') volume := hFi
  have hsplit : ∫ x, F x ∂(μBox3 L') = (∫ x in boxSetND b3 L, F x) +
      ∫ x in boxSetND b3 L' \ boxSetND b3 L, F x := by
    rw [← setIntegral_union disjoint_sdiff_right
      ((measurableSet_boxSetND b3 L').diff (measurableSet_boxSetND b3 L))
      (hFi'.mono_set (box_mono hLL.le)) (hFi'.mono_set sdiff_subset),
      union_sdiff_cancel (box_mono hLL.le)]
  have hA : ∫ x in boxSetND b3 L, F x = ∫ x, (γ₁ x - γ₂ x) *
      ∑ j : Fin 3, h1c V₁ j.succ x * h1c V₂ j.succ x ∂(μBox3 L) := by
    refine integral_congr_ae ?_
    filter_upwards [hV₁, hV₂, ae_restrict_mem (measurableSet_boxSetND b3 L)] with x h1 h2 h3
    simp only [F, h1, h2, heq₁ x h3, heq₂ x h3]
  have hO : |∫ x in boxSetND b3 L' \ boxSetND b3 L, F x| ≤ 3 * η * (‖U‖ * ‖W‖) := by
    have iabs : ∀ j : Fin 3, Integrable (fun x => |h1c U j.succ x| * |h1c W j.succ x|)
        (μBox3 L') := fun j => by
      simpa only [abs_mul] using (integrable_h1c_mul L' U W j.succ j.succ).abs
    have iS : Integrable (fun x => η * ∑ j : Fin 3, |h1c U j.succ x| * |h1c W j.succ x|)
        (μBox3 L') := (integrable_finsetSum _ fun j _ => iabs j).const_mul η
    have iS' : IntegrableOn (fun x => η * ∑ j : Fin 3, |h1c U j.succ x| * |h1c W j.succ x|)
        (boxSetND b3 L') volume := iS
    calc |∫ x in boxSetND b3 L' \ boxSetND b3 L, F x|
        ≤ ∫ x in boxSetND b3 L' \ boxSetND b3 L, |F x| := abs_integral_le_integral_abs
      _ ≤ ∫ x in boxSetND b3 L' \ boxSetND b3 L,
            η * ∑ j : Fin 3, |h1c U j.succ x| * |h1c W j.succ x| := by
          refine setIntegral_mono_on (hFi'.mono_set sdiff_subset).abs (iS'.mono_set sdiff_subset)
            ((measurableSet_boxSetND b3 L').diff (measurableSet_boxSetND b3 L)) fun x hx => ?_
          simp only [F, abs_mul]
          refine mul_le_mul (hout x hx.2) ?_ (abs_nonneg _) hη
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∫ x in boxSetND b3 L', η * ∑ j : Fin 3, |h1c U j.succ x| * |h1c W j.succ x| :=
          setIntegral_mono_set iS' (ae_of_all _ fun x => mul_nonneg hη
            (Finset.sum_nonneg fun j _ => by positivity)) (ae_of_all _ fun x hx => hx.1)
      _ = η * ∑ j : Fin 3, ∫ x, |h1c U j.succ x| * |h1c W j.succ x| ∂(μBox3 L') := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ => iabs j]
      _ ≤ η * ∑ _j : Fin 3, ‖U‖ * ‖W‖ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hη
          exact integral_abs_h1c_mul_le U W j.succ j.succ
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hUW : ‖U‖ * ‖W‖ ≤ liftConst L' c' C' ^ 2 *
      (‖embH1 L' hL' g hg‖ * ‖embH1 L' hL' h hh‖) := by
    refine (mul_le_mul nU nW (norm_nonneg _) ((norm_nonneg _).trans nU)).trans (le_of_eq ?_)
    ring
  have hVV : B * (‖V₁‖ * ‖V₂‖) ≤ B * (‖U‖ * ‖W‖) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hn₁ hn₂ (norm_nonneg _) (norm_nonneg _)) hB
  change |∫ x, F x ∂(μBox3 L')| ≤ _
  rw [hsplit, hA]
  calc _ ≤ B * (‖U‖ * ‖W‖) + 3 * η * (‖U‖ * ‖W‖) :=
        (abs_add_le _ _).trans (add_le_add (hin.trans hVV) hO)
    _ = (B + 3 * η) * (‖U‖ * ‖W‖) := by ring
    _ ≤ (B + 3 * η) * (liftConst L' c' C' ^ 2 *
          (‖embH1 L' hL' g hg‖ * ‖embH1 L' hL' h hh‖)) :=
        mul_le_mul_of_nonneg_left hUW (by positivity)
    _ = _ := by ring

end Transfer

/-! ## Smooth families with a compact parameter -/

section Family

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Derivatives of a slice of a smooth function. -/
theorem iteratedFDeriv_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Θ × R3 → F} (hP : ContDiff ℝ ∞ P) (θ : Θ) (n : ℕ) (x : R3) :
    iteratedFDeriv ℝ n (fun y => P (θ, y)) x =
      (iteratedFDeriv ℝ n P (θ, x)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inr ℝ Θ R3 := by
  have hQ : ContDiff ℝ ∞ fun z : Θ × R3 => P ((θ, 0) + z) :=
    hP.comp (contDiff_const.add contDiff_id)
  have e : (fun y => P (θ, y)) =
      (fun z : Θ × R3 => P ((θ, 0) + z)) ∘ ContinuousLinearMap.inr ℝ Θ R3 := by
    funext y; simp
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hQ x (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left]
  simp

theorem norm_iteratedFDeriv_slice_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Θ × R3 → F} (hP : ContDiff ℝ ∞ P) (θ : Θ) (n : ℕ)
    (x : R3) : ‖iteratedFDeriv ℝ n (fun y => P (θ, y)) x‖ ≤ ‖iteratedFDeriv ℝ n P (θ, x)‖ := by
  rw [iteratedFDeriv_slice hP]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) (by
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ Θ R3))

open scoped FourierTransform in
/-- **A smooth compactly supported family with a compact parameter is bounded in every `H^α`.** -/
theorem exists_sobolev_bound {P : Θ × R3 → ℂ} (hP : ContDiff ℝ ∞ P) {T : Set Θ}
    (hT : IsCompact T) {ρ : ℝ} (hsupp : ∀ θ ∈ T, ∀ x ∉ closedBall (0 : R3) ρ, P (θ, x) = 0)
    {α : ℝ} (hα : 0 < α) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ θ ∈ T,
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (fun x => P (θ, x)) ζ‖ ^ 2) volume ∧
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (fun x => P (θ, x)) ζ‖ ^ 2 ≤ S := by
  obtain ⟨N, hN⟩ := exists_nat_ge (α + 2)
  have hcpt : IsCompact (T ×ˢ closedBall (0 : R3) ρ) := hT.prod (isCompact_closedBall _ _)
  have hB : ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ θ ∈ T, ∀ x ∈ closedBall (0 : R3) ρ,
      ‖iteratedFDeriv ℝ n (fun y => P (θ, y)) x‖ ≤ B := fun n => by
    obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn
      (hP.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).continuousOn
    exact ⟨max B 0, le_max_right _ _, fun θ hθ x hx =>
      (norm_iteratedFDeriv_slice_le hP θ n x).trans ((hB (θ, x) ⟨hθ, hx⟩).trans (le_max_left _ _))⟩
  choose B hB0 hB using hB
  set v := (volume : Measure R3).real (closedBall (0 : R3) ρ)
  -- decay of the Fourier transform
  have hdec : ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ θ ∈ T, ∀ ζ : R3,
      ‖ζ‖ ^ n * ‖𝓕 (fun x => P (θ, x)) ζ‖ ≤ D := fun n => by
    refine ⟨2 ^ n * ∑ p ∈ Finset.range 1 ×ˢ Finset.range (n + 1), B p.2 * v, ?_,
      fun θ hθ ζ => ?_⟩
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ =>
        mul_nonneg (hB0 _) measureReal_nonneg)
    have hs : ContDiff ℝ ∞ fun x => P (θ, x) := hP.comp (contDiff_const.prodMk contDiff_id)
    have hcs : HasCompactSupport fun x => P (θ, x) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : R3) ρ) (hsupp θ hθ)
    have hts : tsupport (fun x => P (θ, x)) ⊆ closedBall (0 : R3) ρ :=
      closure_minimal (fun x hx => by_contra fun h => hx (hsupp θ hθ x h)) isClosed_closedBall
    have hint : ∀ k m : ℕ, Integrable fun x =>
        ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (fun x => P (θ, x)) x‖ := fun k m => by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (continuous_norm.pow k).mul
          (hs.continuous_iteratedFDeriv (m := m) (by exact_mod_cast le_top)).norm
      · exact ((hcs.iteratedFDeriv m).norm).mul_left
    have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (N := (n : ℕ∞))
      (f := fun x => P (θ, x)) (hs.of_le (by exact_mod_cast le_top))
      (fun k m _ _ => hint k m) (k := 0) (n := n) le_rfl le_rfl ζ
    simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Nat.cast_zero, mul_zero,
      zero_add] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by positivity))
    have hp0 : p.1 = 0 := by simpa using (Finset.mem_product.1 hp).1
    simp only [hp0, pow_zero, one_mul]
    have hz : ∀ x ∉ closedBall (0 : R3) ρ,
        ‖iteratedFDeriv ℝ p.2 (fun x => P (θ, x)) x‖ = 0 := fun x hx => by
      rw [norm_eq_zero]
      by_contra hne
      exact hx (hts (support_iteratedFDeriv_subset p.2 hne))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine (setIntegral_mono_on ?_ (integrableOn_const (measure_closedBall_lt_top.ne))
      measurableSet_closedBall fun x hx => hB p.2 θ hθ x hx).trans (le_of_eq ?_)
    · simpa using (hint 0 p.2).integrableOn
    · rw [setIntegral_const, smul_eq_mul, mul_comm]
  obtain ⟨D₀, hD₀, h0⟩ := hdec 0
  obtain ⟨D, hD, h1⟩ := hdec N
  set D' := 2 ^ N * (D₀ + D)
  have hI : Integrable fun ζ : R3 => (1 + ‖ζ‖) ^ (-(4 : ℝ)) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hpt : ∀ θ ∈ T, ∀ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (fun x => P (θ, x)) ζ‖ ^ 2 ≤
      D' ^ 2 * (1 + ‖ζ‖) ^ (-(4 : ℝ)) := fun θ hθ ζ => by
    set F := ‖𝓕 (fun x => P (θ, x)) ζ‖
    have hF : 0 ≤ F := norm_nonneg _
    have hz := norm_nonneg ζ
    have h1z : 0 < 1 + ‖ζ‖ := by positivity
    have e0 := h0 θ hθ ζ
    have e1 := h1 θ hθ ζ
    rw [pow_zero, one_mul] at e0
    have hpow : (1 + ‖ζ‖) ^ N ≤ 2 ^ N * (1 + ‖ζ‖ ^ N) := by
      rcases le_total ‖ζ‖ 1 with h | h
      · calc (1 + ‖ζ‖) ^ N ≤ 2 ^ N := pow_le_pow_left₀ h1z.le (by linarith) N
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (by
            have := pow_nonneg hz N; linarith)
      · calc (1 + ‖ζ‖) ^ N ≤ (2 * ‖ζ‖) ^ N := pow_le_pow_left₀ h1z.le (by linarith) N
          _ = 2 ^ N * ‖ζ‖ ^ N := mul_pow _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (1 + ‖ζ‖) ^ N * F ≤ D' := by
      refine (mul_le_mul_of_nonneg_right hpow hF).trans ?_
      calc 2 ^ N * (1 + ‖ζ‖ ^ N) * F = 2 ^ N * (F + ‖ζ‖ ^ N * F) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add e0 e1) (by positivity)
    have h3 : ‖ζ‖ ^ (2 * α) ≤ (1 + ‖ζ‖) ^ (2 * N : ℝ) * (1 + ‖ζ‖) ^ (-(4 : ℝ)) := by
      rw [← Real.rpow_add h1z]
      calc _ ≤ (1 + ‖ζ‖) ^ (2 * α) := Real.rpow_le_rpow hz (by linarith) (by positivity)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h4 : (1 + ‖ζ‖) ^ (2 * N : ℝ) = ((1 + ‖ζ‖) ^ N) ^ 2 := by
      rw [← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
    calc _ ≤ ((1 + ‖ζ‖) ^ N) ^ 2 * (1 + ‖ζ‖) ^ (-(4 : ℝ)) * F ^ 2 := by
          rw [← h4]; exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = ((1 + ‖ζ‖) ^ N * F) ^ 2 * (1 + ‖ζ‖) ^ (-(4 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 2)
          (Real.rpow_nonneg h1z.le _)
  refine ⟨∫ ζ : R3, D' ^ 2 * (1 + ‖ζ‖) ^ (-(4 : ℝ)), integral_nonneg fun ζ => by positivity,
    fun θ hθ => ?_⟩
  have hs : ContDiff ℝ ∞ fun x => P (θ, x) := hP.comp (contDiff_const.prodMk contDiff_id)
  have hcs : HasCompactSupport fun x => P (θ, x) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : R3) ρ) (hsupp θ hθ)
  have hFc : Continuous (𝓕 fun x => P (θ, x)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) (hs.continuous.integrable_of_hasCompactSupport hcs)
  have hint : Integrable fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (fun x => P (θ, x)) ζ‖ ^ 2 := by
    refine (hI.const_mul (D' ^ 2)).mono' ?_ (ae_of_all _ fun ζ => ?_)
    · exact ((continuous_norm.rpow_const fun _ => Or.inr (by positivity)).mul
        (hFc.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]; exact hpt θ hθ ζ
  exact ⟨hint, integral_mono hint (hI.const_mul _) (hpt θ hθ)⟩

end Family

/-! ## The affine layer glued to the constant `1` -/

section Glue

/-- The affine function `a + l · x`, as a function of `((a, l), x)`. -/
def ell (z : (ℝ × R3) × R3) : ℝ := z.1.1 + ∑ j : Fin 3, z.1.2 j * z.2 j

/-- `1 + χ (ℓ - 1)` with a cutoff `χ`: equal to `ℓ` for `‖x‖_∞ ≤ a` and to `1` for `‖x‖_∞ ≥ b`. -/
def glue (a b : ℝ) (z : (ℝ × R3) × R3) : ℝ := 1 + psiCut a b z.2 * (ell z - 1)

/-- A smooth function equal to `1/t` for `t ≥ m`. -/
def recip (m t : ℝ) : ℝ := Real.smoothTransition (2 * t / m - 1) * t⁻¹

/-- The Liouville potential of the glued function, `ΔE / E`. -/
def gluePot (m a b : ℝ) (z : (ℝ × R3) × R3) : ℂ :=
  (recip m (glue a b z) : ℂ) * ∑ j : Fin 3,
    iteratedFDeriv ℝ 2 (fun z => (glue a b z : ℂ)) z ![(0, b3 j), (0, b3 j)]

theorem contDiff_ell : ContDiff ℝ ∞ ell := by
  have h1 : ∀ j : Fin 3, ContDiff ℝ ∞ fun z : (ℝ × R3) × R3 => z.1.2 j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (contDiff_snd.comp contDiff_fst)
  have h2 : ∀ j : Fin 3, ContDiff ℝ ∞ fun z : (ℝ × R3) × R3 => z.2 j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd
  exact (contDiff_fst.comp contDiff_fst).add (ContDiff.sum fun j _ => (h1 j).mul (h2 j))

theorem contDiff_glue (a b : ℝ) : ContDiff ℝ ∞ (glue a b) :=
  contDiff_const.add (((contDiff_psiCut a b).comp contDiff_snd).mul
    (contDiff_ell.sub contDiff_const))

theorem contDiff_recip {m : ℝ} (hm : 0 < m) : ContDiff ℝ ∞ (recip m) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t (m / 2) with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with u hu
    unfold recip
    rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
    rw [sub_nonpos, div_le_one hm]; linarith
  · have ht : t ≠ 0 := by have : 0 < t := by linarith
                          exact this.ne'
    refine ContDiffAt.mul ?_ (contDiffAt_inv ℝ ht)
    exact (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const m).sub contDiff_const)).contDiffAt

theorem recip_eq {m t : ℝ} (hm : 0 < m) (ht : m ≤ t) : recip m t = t⁻¹ := by
  unfold recip
  rw [Real.smoothTransition.one_of_one_le, one_mul]
  have : 2 ≤ 2 * t / m := by rw [le_div_iff₀ hm]; linarith
  linarith

theorem contDiff_glueC (a b : ℝ) : ContDiff ℝ ∞ fun z => (glue a b z : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_glue a b)

theorem contDiff_gluePot {m : ℝ} (hm : 0 < m) (a b : ℝ) : ContDiff ℝ ∞ (gluePot m a b) := by
  refine (Complex.ofRealCLM.contDiff.comp ((contDiff_recip hm).comp (contDiff_glue a b))).mul
    (ContDiff.sum fun j _ => ?_)
  have h : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 fun z => (glue a b z : ℂ)) :=
    (contDiff_glueC a b).iteratedFDeriv_right (by rfl)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => (ℝ × R3) × R3) ℂ
    ![(0, b3 j), (0, b3 j)]).contDiff.comp h

/-- The Laplacian in `x` of the glued function. -/
theorem laplacian_glue (a b : ℝ) (θ : ℝ × R3) (x : R3) :
    laplacian (fun y => (glue a b (θ, y) : ℂ)) x = ∑ j : Fin 3,
      iteratedFDeriv ℝ 2 (fun z => (glue a b z : ℂ)) (θ, x) ![(0, b3 j), (0, b3 j)] := by
  rw [laplacian_eq_sum_dirDeriv2 b3]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold dirDeriv2
  rw [iteratedFDeriv_slice (contDiff_glueC a b),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> simp

theorem gluePot_eq (m a b : ℝ) (θ : ℝ × R3) (x : R3) :
    gluePot m a b (θ, x) =
      (recip m (glue a b (θ, x)) : ℂ) * laplacian (fun y => (glue a b (θ, y) : ℂ)) x := by
  rw [laplacian_glue]; rfl

theorem glue_outer {a b : ℝ} (hab : a < b) (θ : ℝ × R3) {x : R3} (hx : b ≤ supNorm3 x) :
    glue a b (θ, x) = 1 := by unfold glue; rw [psiCut_eq_zero hab hx, zero_mul, add_zero]

theorem glue_inner {a b : ℝ} (hab : a < b) (θ : ℝ × R3) {x : R3} (hx : supNorm3 x ≤ a) :
    glue a b (θ, x) = ell (θ, x) := by unfold glue; rw [psiCut_eq_one hab hx]; ring

theorem laplacian_ell (θ : ℝ × R3) (x : R3) : laplacian (fun y => (ell (θ, y) : ℂ)) x = 0 := by
  let T : R3 →L[ℝ] ℂ := Complex.ofRealCLM.comp
    (∑ j : Fin 3, θ.2 j • (EuclideanSpace.proj (𝕜 := ℝ) j : R3 →L[ℝ] ℝ))
  have h : ∀ y, HasFDerivAt (fun y => (ell (θ, y) : ℂ)) T y := fun y => by
    have e : (fun y => (ell (θ, y) : ℂ)) = fun y => (θ.1 : ℂ) + T y := by
      funext y; simp [ell, T]
    rw [e]
    exact T.hasFDerivAt.const_add _
  have hf : fderiv ℝ (fun y => (ell (θ, y) : ℂ)) = fun _ => T := funext fun y => (h y).fderiv
  rw [laplacian_eq_sum_dirDeriv2 b3]
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold dirDeriv2
  rw [iteratedFDeriv_two_apply, hf]
  simp

theorem gluePot_inner {a b : ℝ} (hab : a < b) (m : ℝ) (θ : ℝ × R3) {x : R3}
    (hx : supNorm3 x < a) : gluePot m a b (θ, x) = 0 := by
  have h : (fun y => (glue a b (θ, y) : ℂ)) =ᶠ[𝓝 x] fun y => (ell (θ, y) : ℂ) := by
    filter_upwards [(isOpen_lt continuous_supNorm3 continuous_const).mem_nhds hx] with y hy
    rw [glue_inner hab θ (le_of_lt hy)]
  rw [gluePot_eq, (laplacian_congr_nhds h).eq_of_nhds, laplacian_ell, mul_zero]

theorem gluePot_outer {a b : ℝ} (hab : a < b) (m : ℝ) (θ : ℝ × R3) {x : R3}
    (hx : b < supNorm3 x) : gluePot m a b (θ, x) = 0 := by
  have h : (fun y => (glue a b (θ, y) : ℂ)) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [(isOpen_lt continuous_const continuous_supNorm3).mem_nhds hx] with y hy
    rw [glue_outer hab θ (le_of_lt hy), Complex.ofReal_one]
  have h0 : laplacian (fun _ : R3 => (1 : ℂ)) x = 0 := by
    rw [laplacian_eq_sum_dirDeriv2 b3]
    exact Finset.sum_eq_zero fun j _ => by unfold dirDeriv2; rw [iteratedFDeriv_two_apply]; simp
  rw [gluePot_eq, (laplacian_congr_nhds h).eq_of_nhds, h0, mul_zero]

theorem psiCut_mem (a b : ℝ) (x : R3) : 0 ≤ psiCut a b x ∧ psiCut a b x ≤ 1 := by
  have h0 : 0 ≤ psiCut a b x := by
    unfold psiCut cube3
    exact mul_nonneg (mul_nonneg (cut1_nonneg _ _ _) (cut1_nonneg _ _ _)) (cut1_nonneg _ _ _)
  exact ⟨h0, (le_abs_self _).trans (abs_cube3_le_one (abs_cut1_le_one a b) x)⟩

/-- Bounds of the glued function from bounds of the affine function in the cube of size `b`. -/
theorem glue_mem {a b m K : ℝ} (hab : a < b) (hm : m ≤ 1) (hK : 1 ≤ K) {θ : ℝ × R3}
    (h : ∀ x, supNorm3 x ≤ b → m ≤ ell (θ, x) ∧ ell (θ, x) ≤ K) (x : R3) :
    m ≤ glue a b (θ, x) ∧ glue a b (θ, x) ≤ K := by
  rcases le_total b (supNorm3 x) with hx | hx
  · rw [glue_outer hab θ hx]; exact ⟨hm, hK⟩
  · obtain ⟨h1, h2⟩ := h x hx
    obtain ⟨p0, p1⟩ := psiCut_mem a b x
    unfold glue
    constructor
    · nlinarith [mul_nonneg p0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 p1) (sub_nonneg.2 hm)]
    · nlinarith [mul_nonneg p0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 p1) (sub_nonneg.2 hK)]

/-- Two glued functions differ by at most the difference of the two affine functions. -/
theorem abs_glue_sub_le {a b η : ℝ} (hab : a < b) (hη : 0 ≤ η) {θ₁ θ₂ : ℝ × R3}
    (h : ∀ x, supNorm3 x ≤ b → |ell (θ₁, x) - ell (θ₂, x)| ≤ η) (x : R3) :
    |glue a b (θ₁, x) - glue a b (θ₂, x)| ≤ η := by
  rcases le_total b (supNorm3 x) with hx | hx
  · rw [glue_outer hab _ hx, glue_outer hab _ hx, sub_self, abs_zero]; exact hη
  · obtain ⟨p0, p1⟩ := psiCut_mem a b x
    have e : glue a b (θ₁, x) - glue a b (θ₂, x) =
        psiCut a b x * (ell (θ₁, x) - ell (θ₂, x)) := by unfold glue; ring
    rw [e, abs_mul, abs_of_nonneg p0]
    exact (mul_le_mul p1 (h x hx) (abs_nonneg _) zero_le_one).trans_eq (one_mul η)

end Glue

/-! ## The extension of a conductivity -/

section Extension

/-- The extension of `s = √γ` from the box: `s` in the box, the glued affine function outside. -/
def extSqrt (L a b : ℝ) (s : R3 → ℝ) (θ : ℝ × R3) (x : R3) : ℝ :=
  glue a b (θ, x) + (closedBox L).indicator (fun y => s y - ell (θ, y)) x

variable {L R a b : ℝ} {s : R3 → ℝ} {θ : ℝ × R3}

theorem extSqrt_out (hlay : ∀ x ∈ closedBox L, R < ‖x‖ → s x = ell (θ, x)) {x : R3}
    (hx : R < ‖x‖) : extSqrt L a b s θ x = glue a b (θ, x) := by
  unfold extSqrt
  by_cases h : x ∈ closedBox L
  · rw [indicator_of_mem h, hlay x h hx, sub_self, add_zero]
  · rw [indicator_of_notMem h, add_zero]

theorem extSqrt_in (hLa : L / 2 ≤ a) (hab : a < b) {x : R3} (hx : x ∈ closedBox L) :
    extSqrt L a b s θ x = s x := by
  unfold extSqrt
  rw [indicator_of_mem hx, glue_inner hab θ ((mem_closedBox_iff.1 hx).trans hLa)]
  ring

theorem extSqrt_ev_out (hlay : ∀ x ∈ closedBox L, R < ‖x‖ → s x = ell (θ, x)) {x : R3}
    (hx : R < ‖x‖) : extSqrt L a b s θ =ᶠ[𝓝 x] fun y => glue a b (θ, y) := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  exact extSqrt_out hlay hy

theorem extSqrt_ev_in (hRL : 2 * R < L) (hLa : L / 2 ≤ a) (hab : a < b) {x : R3}
    (hx : ‖x‖ ≤ R) : extSqrt L a b s θ =ᶠ[𝓝 x] s := by
  have h : supNorm3 x < L / 2 := (supNorm3_le_norm x).trans_lt (by linarith)
  filter_upwards [(isOpen_lt continuous_supNorm3 continuous_const).mem_nhds h] with y hy
  exact extSqrt_in hLa hab (mem_closedBox_iff.2 (le_of_lt hy))

theorem contDiff_glue_slice (a b : ℝ) (θ : ℝ × R3) : ContDiff ℝ ∞ fun y => glue a b (θ, y) :=
  (contDiff_glue a b).comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_extSqrt (hRL : 2 * R < L) (hLa : L / 2 ≤ a) (hab : a < b)
    (hs : ContDiff ℝ 2 s) (hlay : ∀ x ∈ closedBox L, R < ‖x‖ → s x = ell (θ, x)) :
    ContDiff ℝ 2 (extSqrt L a b s θ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases le_or_gt ‖x‖ R with h | h
  · exact hs.contDiffAt.congr_of_eventuallyEq (extSqrt_ev_in hRL hLa hab h)
  · exact (contDiff_two_of_top (contDiff_glue_slice a b θ)).contDiffAt.congr_of_eventuallyEq
      (extSqrt_ev_out hlay h)

theorem extSqrt_eq_one (hRL : 2 * R < L) (hLa : L / 2 ≤ a) (hab : a < b)
    (hlay : ∀ x ∈ closedBox L, R < ‖x‖ → s x = ell (θ, x)) {x : R3} (hx : b ≤ supNorm3 x) :
    extSqrt L a b s θ x = 1 := by
  rw [extSqrt_out hlay (by linarith [supNorm3_le_norm x]), glue_outer hab θ hx]

/-- The potential of the extension: the old one in the ball, plus that of the glued function. -/
theorem liouvillePotential_ext (hRL : 2 * R < L) (hLa : L / 2 < a) (hab : a < b) {m : ℝ}
    (hm : 0 < m) {γ : R3 → ℝ} (hs : s = fun x => √(γ x))
    (hlay : ∀ x ∈ closedBox L, R < ‖x‖ → s x = ell (θ, x))
    (hpos : ∀ x, m ≤ extSqrt L a b s θ x) :
    liouvillePotentialReal (fun x => extSqrt L a b s θ x ^ 2) = fun x =>
      (closedBall (0 : R3) R).indicator (liouvillePotentialReal γ) x + gluePot m a b (θ, x) := by
  have e : realCondSqrt (fun x => extSqrt L a b s θ x ^ 2) =
      fun x => (extSqrt L a b s θ x : ℂ) := by
    funext x
    unfold realCondSqrt
    rw [Real.sqrt_sq (hm.le.trans (hpos x))]
  funext x
  unfold liouvillePotentialReal liouvillePotential
  rw [e]
  rcases le_or_gt ‖x‖ R with h | h
  · have h1 : (fun y => (extSqrt L a b s θ y : ℂ)) =ᶠ[𝓝 x] realCondSqrt γ := by
      filter_upwards [extSqrt_ev_in (s := s) (θ := θ) hRL hLa.le hab h] with y hy
      rw [hy, hs]; rfl
    rw [indicator_of_mem (mem_closedBall_zero_iff.2 h), (laplacian_congr_nhds h1).eq_of_nhds,
      gluePot_inner hab m θ ((supNorm3_le_norm x).trans_lt (by linarith)), add_zero]
    congr 1
    exact h1.eq_of_nhds
  · have h1 : (fun y => (extSqrt L a b s θ y : ℂ)) =ᶠ[𝓝 x] fun y => (glue a b (θ, y) : ℂ) := by
      filter_upwards [extSqrt_ev_out (a := a) (b := b) hlay h] with y hy
      rw [hy]
    have h2 : extSqrt L a b s θ x = glue a b (θ, x) := extSqrt_out hlay h
    rw [indicator_of_notMem (by rw [mem_closedBall_zero_iff]; exact not_le.2 h),
      (laplacian_congr_nhds h1).eq_of_nhds, zero_add, gluePot_eq, recip_eq hm (h2 ▸ hpos x),
      Complex.ofReal_inv]
    beta_reduce
    rw [h2]
    ring

/-- Bounds of the affine function in a slightly larger cube. -/
theorem ell_mem {A k K : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (hLb : L / 2 ≤ b)
    (hθ : ∀ j, |θ.2 j| ≤ A)
    (h : ∀ x ∈ closedBox L, R < ‖x‖ → k ≤ ell (θ, x) ∧ ell (θ, x) ≤ K) (y : R3)
    (hy : supNorm3 y ≤ b) :
    k - 3 * A * (b - L / 2) ≤ ell (θ, y) ∧ ell (θ, y) ≤ K + 3 * A * (b - L / 2) := by
  have corner : ∀ t : Fin 3 → ℝ, (∀ j, |t j| = L / 2) →
      k ≤ θ.1 + ∑ j, θ.2 j * t j ∧ θ.1 + ∑ j, θ.2 j * t j ≤ K := fun t ht => by
    refine h (WithLp.toLp 2 t) (fun j => (ht j).le) ?_
    have : |t 0| ≤ supNorm3 (WithLp.toLp 2 t) := abs_le_supNorm3 (WithLp.toLp 2 t) 0
    rw [ht 0] at this
    linarith [supNorm3_le_norm (WithLp.toLp 2 t)]
  have hyj : ∀ j, |θ.2 j * y j| ≤ |θ.2 j| * (L / 2) + A * (b - L / 2) := fun j => by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left ((abs_le_supNorm3 y j).trans hy) (abs_nonneg (θ.2 j))
    have h2 := mul_le_mul_of_nonneg_right (hθ j) (sub_nonneg.2 hLb)
    linarith
  have ex : ∀ σ : ℝ, |σ| = 1 → ∃ t : Fin 3 → ℝ, (∀ j, |t j| = L / 2) ∧
      ∀ j, θ.2 j * t j = σ * (|θ.2 j| * (L / 2)) := fun σ hσ1 => by
    refine ⟨fun j => if 0 ≤ θ.2 j then σ * (L / 2) else -(σ * (L / 2)), fun j => ?_, fun j => ?_⟩
    · beta_reduce
      split_ifs
      · rw [abs_mul, hσ1, one_mul, abs_of_pos (by linarith)]
      · rw [abs_neg, abs_mul, hσ1, one_mul, abs_of_pos (by linarith)]
    · beta_reduce
      split_ifs with h0
      · rw [abs_of_nonneg h0]; ring
      · rw [abs_of_neg (not_le.1 h0)]; ring
  obtain ⟨t, ht, ht'⟩ := ex (-1) (by simp)
  obtain ⟨u, hu, hu'⟩ := ex 1 (by simp)
  have c1 := (corner t ht).1
  have c2 := (corner u hu).2
  have b0 := abs_le.1 (hyj 0)
  have b1 := abs_le.1 (hyj 1)
  have b2 := abs_le.1 (hyj 2)
  unfold ell
  simp only [Fin.sum_univ_three, ht', hu'] at c1 c2 ⊢
  constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2]

end Extension

/-! ## The a priori class, and the extension in the class of the full-data theorem -/

section Class

variable {L R c C Λ M β N α S_H : ℝ}

open scoped FourierTransform in
/-- **The a priori class.** An affine layer for `√γ` (`AffineLayerClass`), a bound `N` on the
Liouville potential `q = Δ√γ / √γ` in the ball `B̄(0, R)`, and an `H^α` bound `S_H` on `q` cut off
to that ball. In the box, `q` vanishes off the ball. -/
structure AffineAprioriClass (L R c C Λ M β N α S_H : ℝ) (γ : R3 → ℝ) : Prop
    extends AffineLayerClass L R c C Λ M β γ where
  pot : ∀ x ∈ closedBall (0 : R3) R, ‖liouvillePotentialReal γ x‖ ≤ N
  sob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
    ‖𝓕 ((closedBall (0 : R3) R).indicator (liouvillePotentialReal γ)) ζ‖ ^ 2) volume
  sob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
    ‖𝓕 ((closedBall (0 : R3) R).indicator (liouvillePotentialReal γ)) ζ‖ ^ 2 ≤ S_H ^ 2

/-- Width of the collar in which the affine function is brought to `1`. -/
def collarWidth (L c C : ℝ) : ℝ := √c / (6 * slopeConst L C)

/-- The extended conductivity. -/
def extCond (L c C : ℝ) (γ : R3 → ℝ) (θ : ℝ × R3) (x : R3) : ℝ :=
  extSqrt L (L / 2 + collarWidth L c C / 2) (L / 2 + collarWidth L c C) (fun y => √(γ y)) θ x ^ 2

/-- Side of the larger box. -/
def bigSide (L c C : ℝ) : ℝ := 4 * (L / 2 + collarWidth L c C) + 1

/-- Lower and upper bound for the square root of the extended conductivity. -/
def extLow (c : ℝ) : ℝ := min 1 (√c / 2)

/-- Upper bound for the square root of the extended conductivity. -/
def extHigh (C : ℝ) : ℝ := 1 + 2 * √C

/-- `θ = (a, l)` are the coefficients of the layer of `γ`. -/
structure IsLayer (L R C : ℝ) (γ : R3 → ℝ) (θ : ℝ × R3) : Prop where
  eq : ∀ x ∈ closedBox L, R < ‖x‖ → √(γ x) = ell (θ, x)
  slope : ∀ j, |θ.2 j| ≤ slopeConst L C
  mem : θ ∈ closedBall (0 : ℝ × R3) (√C + 2 * slopeConst L C)

theorem slopeConst_pos (hL : 0 < L) (hC : 0 < C) : 0 < slopeConst L C := by
  unfold slopeConst; have := Real.sqrt_pos.2 hC; positivity

theorem collarWidth_pos (hL : 0 < L) (hc : 0 < c) (hC : 0 < C) : 0 < collarWidth L c C := by
  have h1 := slopeConst_pos hL hC
  have h2 := Real.sqrt_pos.2 hc
  unfold collarWidth; positivity

theorem extLow_pos (hc : 0 < c) : 0 < extLow c :=
  lt_min one_pos (half_pos (Real.sqrt_pos.2 hc))

/-- Every conductivity of the class has a layer. -/
theorem exists_isLayer (hL : 0 < L) (hc : 0 < c) {σ : ℝ} (hσR : R < σ)
    (hσL : σ < L / 2) {γ : R3 → ℝ} (h : AffineLayerClass L R c C Λ M β γ) :
    ∃ θ : ℝ × R3, IsLayer L R C γ θ ∧
      AffineLayer L σ (√c) (slopeConst L C) γ (fun x => √(γ x)) θ.1 fun j => θ.2 j := by
  obtain ⟨a, l, hl⟩ := h.exists_affineLayer hL hc hσR hσL
  obtain ⟨a', l', hl'⟩ := h.layer
  have hcl : ∀ v : Fin 3 → ℝ, (∀ j, |v j| ≤ L / 2) → (∃ j, |v j| = L / 2) →
      √(γ (WithLp.toLp 2 v)) = a + ∑ j, l j * v j ∧
      √(γ (WithLp.toLp 2 v)) = a' + ∑ j, l' j * v j := fun v hv ⟨i, hi⟩ => by
    have h1 : supNorm3 (WithLp.toLp 2 v) ≤ L / 2 := mem_closedBox_iff.1 hv
    have h2 : |v i| ≤ supNorm3 (WithLp.toLp 2 v) := abs_le_supNorm3 (WithLp.toLp 2 v) i
    rw [hi] at h2
    exact ⟨hl.eq _ (hσL.le.trans h2) h1,
      hl' _ hv (by linarith [supNorm3_le_norm (WithLp.toLp 2 v)])⟩
  -- the two representations of the layer agree
  have ha : 2 * a = √(γ (WithLp.toLp 2 fun _ => L / 2)) + √(γ (WithLp.toLp 2 fun _ => -(L / 2))) ∧
      a = a' := by
    have p := hcl (fun _ => L / 2) (fun _ => (abs_of_pos (by positivity)).le)
      ⟨0, abs_of_pos (by positivity)⟩
    have q := hcl (fun _ => -(L / 2)) (fun _ => by rw [abs_neg, abs_of_pos (by positivity)])
      ⟨0, by rw [abs_neg, abs_of_pos (by positivity)]⟩
    simp only [Fin.sum_univ_three] at p q
    constructor <;> linarith [p.1, p.2, q.1, q.2]
  have hll : ∀ j, l j = l' j := fun j => by
    have p := hcl (Pi.single j (L / 2)) (fun i => by
      rcases eq_or_ne i j with rfl | hij
      · rw [Pi.single_eq_same, abs_of_pos (by positivity)]
      · rw [Pi.single_eq_of_ne hij, abs_zero]; positivity)
      ⟨j, by rw [Pi.single_eq_same, abs_of_pos (by positivity)]⟩
    have e : ∀ l : Fin 3 → ℝ, ∑ i, l i * (Pi.single j (L / 2) : Fin 3 → ℝ) i = l j * (L / 2) :=
      fun l => by simp [Pi.single_apply]
    rw [e, e] at p
    have : l j * (L / 2) = l' j * (L / 2) := by linarith [p.1, p.2, ha.2]
    exact mul_right_cancel₀ (by positivity) this
  have hsq : ∀ x, √(γ x) ≤ √C := fun x => Real.sqrt_le_sqrt (h.bnd x).2
  have hA : 0 ≤ slopeConst L C := (abs_nonneg _).trans (hl.slope 0)
  refine ⟨(a, WithLp.toLp 2 l), ⟨fun x hx hxR => ?_, hl.slope, ?_⟩, hl⟩
  · rw [hl' x hx hxR]
    simp only [ell, ha.2, hll]
  · rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ?_ ?_
    · have h0 : 0 ≤ a := by
        linarith [ha.1, Real.sqrt_nonneg (γ (WithLp.toLp 2 fun _ => L / 2)),
          Real.sqrt_nonneg (γ (WithLp.toLp 2 fun _ => -(L / 2)))]
      rw [Real.norm_of_nonneg h0]
      linarith [ha.1, hsq (WithLp.toLp 2 fun _ => L / 2), hsq (WithLp.toLp 2 fun _ => -(L / 2))]
    · refine (norm_le_two_supNorm3 _).trans ?_
      obtain ⟨i, hi⟩ := exists_abs_eq_supNorm3 (WithLp.toLp 2 l)
      rw [← hi]
      linarith [hl.slope i, Real.sqrt_nonneg C]

end Class

section ExtClass

variable {L R c C Λ M β N α S_H : ℝ}

/-- Bounds of the affine function where the extension uses it. -/
theorem IsLayer.ell_mem' (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c) {γ : R3 → ℝ}
    (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) {θ : ℝ × R3} (hθ : IsLayer L R C γ θ) (y : R3)
    (hy : supNorm3 y ≤ L / 2 + collarWidth L c C) :
    extLow c ≤ ell (θ, y) ∧ ell (θ, y) ≤ extHigh C := by
  have hC : 0 < C := hc.trans_le ((hb 0).1.trans (hb 0).2)
  have hA := slopeConst_pos hL hC
  have hw := collarWidth_pos hL hc hC
  have hcC : √c ≤ √C := Real.sqrt_le_sqrt ((hb 0).1.trans (hb 0).2)
  have h := ell_mem (b := L / 2 + collarWidth L c C) hL hRL (by linarith) hθ.slope
    (k := √c) (K := √C) (fun x hx hxR => by
      rw [← hθ.eq x hx hxR]
      exact ⟨Real.sqrt_le_sqrt (hb x).1, Real.sqrt_le_sqrt (hb x).2⟩) y hy
  have e : 3 * slopeConst L C * (L / 2 + collarWidth L c C - L / 2) = √c / 2 := by
    unfold collarWidth; field_simp; ring
  rw [e] at h
  have h1 : extLow c ≤ √c / 2 := min_le_right _ _
  unfold extHigh
  constructor <;> linarith [h.1, h.2, Real.sqrt_nonneg c]

theorem glue_mem_ext (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c) {γ : R3 → ℝ}
    (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) {θ : ℝ × R3} (hθ : IsLayer L R C γ θ) (x : R3) :
    extLow c ≤ glue (L / 2 + collarWidth L c C / 2) (L / 2 + collarWidth L c C) (θ, x) ∧
      glue (L / 2 + collarWidth L c C / 2) (L / 2 + collarWidth L c C) (θ, x) ≤ extHigh C := by
  have hC : 0 < C := hc.trans_le ((hb 0).1.trans (hb 0).2)
  have hw := collarWidth_pos hL hc hC
  refine glue_mem (by linarith) (min_le_left _ _) ?_ (fun y hy => hθ.ell_mem' hL hRL hc hb y hy) x
  unfold extHigh; linarith [Real.sqrt_nonneg C]

theorem extSqrt_mem (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c) {γ : R3 → ℝ}
    (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) {θ : ℝ × R3} (hθ : IsLayer L R C γ θ) (x : R3) :
    extLow c ≤ extSqrt L (L / 2 + collarWidth L c C / 2) (L / 2 + collarWidth L c C)
        (fun y => √(γ y)) θ x ∧
      extSqrt L (L / 2 + collarWidth L c C / 2) (L / 2 + collarWidth L c C)
        (fun y => √(γ y)) θ x ≤ extHigh C := by
  have hC : 0 < C := hc.trans_le ((hb 0).1.trans (hb 0).2)
  have hw := collarWidth_pos hL hc hC
  rcases le_or_gt ‖x‖ R with h | h
  · rw [extSqrt_in (by linarith) (by linarith)
      (mem_closedBox_iff.2 ((supNorm3_le_norm x).trans (by linarith)))]
    have h1 := Real.sqrt_le_sqrt (hb x).1
    have h2 := Real.sqrt_le_sqrt (hb x).2
    have h3 : extLow c ≤ √c / 2 := min_le_right _ _
    unfold extHigh
    constructor <;> linarith [Real.sqrt_nonneg c, Real.sqrt_nonneg C]
  · rw [extSqrt_out hθ.eq h]
    exact glue_mem_ext hL hRL hc hb hθ x

theorem extCond_mem (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c) {γ : R3 → ℝ}
    (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) {θ : ℝ × R3} (hθ : IsLayer L R C γ θ) (x : R3) :
    extLow c ^ 2 ≤ extCond L c C γ θ x ∧ extCond L c C γ θ x ≤ extHigh C ^ 2 := by
  obtain ⟨h1, h2⟩ := extSqrt_mem hL hRL hc hb hθ x
  exact ⟨pow_le_pow_left₀ (extLow_pos hc).le h1 2,
    pow_le_pow_left₀ ((extLow_pos hc).le.trans h1) h2 2⟩

theorem extCond_eq (hL : 0 < L) (hc : 0 < c) {γ : R3 → ℝ} (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C)
    (θ : ℝ × R3) {x : R3} (hx : x ∈ closedBox L) : extCond L c C γ θ x = γ x := by
  have hw := collarWidth_pos hL hc (hc.trans_le ((hb 0).1.trans (hb 0).2))
  unfold extCond
  rw [extSqrt_in (by linarith) (by linarith) hx, Real.sq_sqrt (hc.le.trans (hb x).1)]

theorem contDiff_extCond (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c) {γ : R3 → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) {θ : ℝ × R3} (hθ : IsLayer L R C γ θ) :
    ContDiff ℝ 2 (extCond L c C γ θ) := by
  have hw := collarWidth_pos hL hc (hc.trans_le ((hb 0).1.trans (hb 0).2))
  exact (contDiff_extSqrt hRL (by linarith) (by linarith)
    (hγ.sqrt fun x => (hc.trans_le (hb x).1).ne') hθ.eq).pow 2

/-- A continuous function on `Θ × ℝ³` is bounded over a ball of parameters and a ball in `ℝ³`. -/
theorem exists_bound_family {F : Type*} [NormedAddCommGroup F] {P : (ℝ × R3) × R3 → F}
    (hP : Continuous P) (r ρ : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ θ ∈ closedBall (0 : ℝ × R3) r,
      ∀ x ∈ closedBall (0 : R3) ρ, ‖P (θ, x)‖ ≤ B := by
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℝ × R3) r).prod
    (isCompact_closedBall (0 : R3) ρ)).exists_bound_of_continuousOn hP.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun θ hθ x hx => (hB (θ, x) ⟨hθ, hx⟩).trans (le_max_left _ _)⟩

/-- Gradient bound of the extension, uniform over the class. -/
theorem exists_grad_bound (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c) (hcC : c ≤ C)
    (hΛ : 0 ≤ Λ) (ρ : ℝ) : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ (γ : R3 → ℝ) (_ : AffineLayerClass L R c C Λ M β γ)
      (θ : ℝ × R3) (_ : IsLayer L R C γ θ), ∀ x ∈ closedBall (0 : R3) ρ, ∀ j : Fin 3,
        |fderiv ℝ (extCond L c C γ θ) x (b3 j)| ≤ M₁ := by
  have hw := collarWidth_pos hL hc (hc.trans_le hcC)
  set a := L / 2 + collarWidth L c C / 2 with ha
  set b := L / 2 + collarWidth L c C with hb
  obtain ⟨P, hPe⟩ : ∃ P : (ℝ × R3) × R3 → ℝ, P = fun z => glue a b z ^ 2 := ⟨_, rfl⟩
  have hP : ContDiff ℝ ∞ P := hPe ▸ (contDiff_glue a b).pow 2
  have hP1 : Continuous fun z => iteratedFDeriv ℝ 1 P z :=
    hP.continuous_iteratedFDeriv (m := 1) (by exact_mod_cast le_top)
  obtain ⟨B, hB0, hB⟩ := exists_bound_family hP1 (√C + 2 * slopeConst L C) ρ
  refine ⟨max Λ B, hΛ.trans (le_max_left _ _), fun γ h θ hθ x hx j => ?_⟩
  have hj : ‖b3 j‖ = 1 := b3.norm_eq_one j
  rcases le_or_gt ‖x‖ R with hxR | hxR
  · have e : extCond L c C γ θ =ᶠ[𝓝 x] γ := by
      have hlt : supNorm3 x < L / 2 := (supNorm3_le_norm x).trans_lt (by linarith)
      filter_upwards [(isOpen_lt continuous_supNorm3 continuous_const).mem_nhds hlt] with y hy
      exact extCond_eq hL hc h.bnd θ (mem_closedBox_iff.2 (le_of_lt hy))
    rw [e.fderiv_eq]
    have h1 := (fderiv ℝ γ x).le_opNorm (b3 j)
    rw [hj, mul_one] at h1
    exact (h1.trans (h.grad.grad x (mem_closedBox_iff.2
      ((supNorm3_le_norm x).trans (by linarith))))).trans (le_max_left _ _)
  · have e : extCond L c C γ θ =ᶠ[𝓝 x] fun y => P (θ, y) := by
      filter_upwards [extSqrt_ev_out (a := a) (b := b) hθ.eq hxR] with y hy
      unfold extCond; rw [hy, hPe]
    rw [e.fderiv_eq]
    have h1 := (fderiv ℝ (fun y => P (θ, y)) x).le_opNorm (b3 j)
    rw [hj, mul_one, ← norm_iteratedFDeriv_one] at h1
    exact (h1.trans ((norm_iteratedFDeriv_slice_le hP θ 1 x).trans (hB θ hθ.mem x hx))).trans
      (le_max_right _ _)

open scoped FourierTransform in
/-- **The extension belongs to the class of the full-data theorem on the larger box**, with
constants that depend only on the class of `γ`. -/
theorem exists_aprioriClass (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c) (hcC : c ≤ C)
    (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hα : 0 < α) :
    ∃ M₁ N' S' : ℝ, 0 ≤ M₁ ∧ 0 ≤ N' ∧ 0 ≤ S' ∧ ∀ (γ : R3 → ℝ)
      (_ : AffineAprioriClass L R c C Λ M β N α S_H γ) (θ : ℝ × R3) (_ : IsLayer L R C γ θ),
      AprioriClass (closedBall (0 : R3) (2 * (L / 2 + collarWidth L c C))) (bigSide L c C)
        (extLow c ^ 2) (extHigh C ^ 2) M₁ N' α S' (extCond L c C γ θ) := by
  have hw := collarWidth_pos hL hc (hc.trans_le hcC)
  have hm := extLow_pos hc
  set a := L / 2 + collarWidth L c C / 2 with ha
  set b := L / 2 + collarWidth L c C with hb
  have hLa : L / 2 < a := by linarith
  have hab : a < b := by linarith
  have hP := contDiff_gluePot hm a b
  have hout : ∀ (θ : ℝ × R3) (x : R3), x ∉ closedBall (0 : R3) (2 * b) →
      gluePot (extLow c) a b (θ, x) = 0 := fun θ x hx => by
    refine gluePot_outer hab _ θ ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    linarith [norm_le_two_supNorm3 x]
  obtain ⟨M₁, hM₁, HM⟩ := exists_grad_bound (M := M) (β := β) hL hRL hc hcC hΛ (bigSide L c C)
  obtain ⟨B, hB0, hB⟩ := exists_bound_family hP.continuous (√C + 2 * slopeConst L C) (2 * b)
  obtain ⟨S, hS0, hS⟩ := exists_sobolev_bound hP
    (isCompact_closedBall (0 : ℝ × R3) (√C + 2 * slopeConst L C)) (ρ := 2 * b)
    (fun θ _ x hx => hout θ x hx) hα
  refine ⟨M₁, N + B, √(2 * S_H ^ 2 + 2 * S), hM₁, by positivity, Real.sqrt_nonneg _,
    fun γ h θ hθ => ?_⟩
  have hsup : ∀ x, x ∉ closedBall (0 : R3) (2 * b) → b < supNorm3 x := fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    linarith [norm_le_two_supNorm3 x]
  have hone : ∀ x, x ∉ closedBall (0 : R3) (2 * b) → extCond L c C γ θ x = 1 := fun x hx => by
    unfold extCond
    rw [extSqrt_eq_one hRL hLa.le hab hθ.eq (hsup x hx).le, one_pow]
  have hcd := contDiff_extCond hL hRL hc h.contDiff h.bnd hθ
  have hpos : ∀ x, 0 < extCond L c C γ θ x := fun x =>
    (pow_pos hm 2).trans_le (extCond_mem hL hRL hc h.bnd hθ x).1
  have hq : liouvillePotentialReal (extCond L c C γ θ) = fun x =>
      (closedBall (0 : R3) R).indicator (liouvillePotentialReal γ) x +
        gluePot (extLow c) a b (θ, x) :=
    liouvillePotential_ext hRL hLa hab hm rfl hθ.eq fun x => (extSqrt_mem hL hRL hc h.bnd hθ x).1
  have hsupp : tsupport (fun x => extCond L c C γ θ x - 1) ⊆ closedBall (0 : R3) (2 * b) :=
    closure_minimal (fun x hx => by_contra fun hx' => hx (sub_eq_zero.2 (hone x hx')))
      isClosed_closedBall
  have hpot : ∀ x, ‖gluePot (extLow c) a b (θ, x)‖ ≤ B := fun x => by
    by_cases hx : x ∈ closedBall (0 : R3) (2 * b)
    · exact hB θ hθ.mem x hx
    · rw [hout θ x hx, norm_zero]; exact hB0
  -- integrability of the two parts of the potential
  have hqc : Continuous (liouvillePotentialReal (extCond L c C γ θ)) := by
    have hs := contDiff_realCondSqrt hcd hpos
    have hl : Continuous (laplacian (realCondSqrt (extCond L c C γ θ))) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 b3 (realCondSqrt (extCond L c C γ θ)))]
      exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b3 j hs
    exact hl.div hs.continuous (realCondSqrt_ne_zero hpos)
  have hqi : Integrable (liouvillePotentialReal (extCond L c C γ θ)) :=
    hqc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall _ _)
      fun x hx => liouvillePotentialReal_eq_zero_of_notMem_tsupport fun h' => hx (hsupp h'))
  have hpi : Integrable fun x => gluePot (extLow c) a b (θ, x) :=
    (hP.continuous.comp
      (by fun_prop : Continuous fun x : R3 => (θ, x))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall _ _) (hout θ))
  have hii : Integrable ((closedBall (0 : R3) R).indicator (liouvillePotentialReal γ)) := by
    refine (hqi.sub hpi).congr (ae_of_all _ fun x => ?_)
    rw [Pi.sub_apply, hq]; ring
  have hF : ∀ ζ, 𝓕 (liouvillePotentialReal (extCond L c C γ θ)) ζ =
      𝓕 ((closedBall (0 : R3) R).indicator (liouvillePotentialReal γ)) ζ +
        𝓕 (fun x => gluePot (extLow c) a b (θ, x)) ζ := fun ζ => by
    rw [hq]
    simp only [Real.fourier_eq, smul_add]
    exact integral_add ((Real.fourierIntegral_convergent_iff ζ).2 hii)
      ((Real.fourierIntegral_convergent_iff ζ).2 hpi)
  have hFc : Continuous (𝓕 (liouvillePotentialReal (extCond L c C γ θ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hqi
  obtain ⟨hSi, hSle⟩ := hS θ hθ.mem
  have hdom := (h.sob_int.const_mul 2).add (hSi.const_mul 2)
  have hpt : ∀ ζ : R3, ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (liouvillePotentialReal (extCond L c C γ θ)) ζ‖ ^ 2 ≤
      2 * (‖ζ‖ ^ (2 * α) *
        ‖𝓕 ((closedBall (0 : R3) R).indicator (liouvillePotentialReal γ)) ζ‖ ^ 2) +
      2 * (‖ζ‖ ^ (2 * α) * ‖𝓕 (fun x => gluePot (extLow c) a b (θ, x)) ζ‖ ^ 2) := fun ζ => by
    rw [hF ζ]
    set u := 𝓕 ((closedBall (0 : R3) R).indicator (liouvillePotentialReal γ)) ζ
    set v := 𝓕 (fun x => gluePot (extLow c) a b (θ, x)) ζ
    have h1 : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
      nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (norm_nonneg ζ) (2 * α))
    linarith
  have hint : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (liouvillePotentialReal (extCond L c C γ θ)) ζ‖ ^ 2) volume := by
    refine hdom.mono' ?_ (ae_of_all _ fun ζ => ?_)
    · exact ((continuous_norm.rpow_const fun _ => Or.inr (by positivity)).mul
        (hFc.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]; exact hpt ζ
  refine ⟨hcd, hsupp, extCond_mem hL hRL hc h.bnd hθ, fun x hx j => ?_, fun x => ?_, hint, ?_⟩
  · refine HM γ h.toAffineLayerClass θ hθ x ?_ j
    have h1 := mem_closedBox_iff.1 (mem_closedBox_of_mem_box hx)
    rw [mem_closedBall_zero_iff]
    linarith [norm_le_two_supNorm3 x]
  · rw [hq]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hpot x))
    by_cases hx : x ∈ closedBall (0 : R3) R
    · rw [indicator_of_mem hx]; exact h.pot x hx
    · rw [indicator_of_notMem hx, norm_zero]; exact hN
  · rw [Real.sq_sqrt (by positivity)]
    refine (integral_mono hint hdom hpt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (h.sob_int.const_mul 2) (hSi.const_mul 2), integral_const_mul,
      integral_const_mul]
    linarith [h.sob_le]

end ExtClass

/-! ## The theorem -/

section Main

open scoped FourierTransform

variable {L R c C Λ M β N α S_H : ℝ}

/-- Closeness of the layers controls the affine functions in any cube. -/
theorem abs_ell_sub_le {σ m A η b : ℝ} (hσ0 : 0 < σ) (hσL : σ < L / 2) (hη : 0 ≤ η)
    {γ₁ γ₂ s₁ s₂ : R3 → ℝ} {θ₁ θ₂ : ℝ × R3}
    (h₁ : AffineLayer L σ m A γ₁ s₁ θ₁.1 fun j => θ₁.2 j)
    (h₂ : AffineLayer L σ m A γ₂ s₂ θ₂.1 fun j => θ₂.2 j)
    (h : LayersClose L σ η s₁ s₂ (fun j => θ₁.2 j) fun j => θ₂.2 j) (y : R3)
    (hy : supNorm3 y ≤ b) :
    |ell (θ₁, y) - ell (θ₂, y)| ≤ (1 + L / 2 + 3 * b) * η := by
  have hl := h.2
  set z : R3 := σ • EuclideanSpace.single 0 1 with hz
  have z0 : z 0 = σ := by simp [hz]
  have z1 : z 1 = 0 := by simp [hz]
  have z2 : z 2 = 0 := by simp [hz]
  have hzs : supNorm3 z = σ := by
    refine le_antisymm ?_ ?_
    · obtain ⟨i, hi⟩ := exists_abs_eq_supNorm3 z
      rw [← hi]
      fin_cases i
      · change |z 0| ≤ σ; rw [z0, abs_of_pos hσ0]
      · change |z 1| ≤ σ; rw [z1, abs_zero]; exact hσ0.le
      · change |z 2| ≤ σ; rw [z2, abs_zero]; exact hσ0.le
    · have := abs_le_supNorm3 z 0
      rwa [z0, abs_of_pos hσ0] at this
  have e₁ := h₁.eq z hzs.ge (hzs.le.trans hσL.le)
  have e₂ := h₂.eq z hzs.ge (hzs.le.trans hσL.le)
  have hs := abs_le.1 (h.1 z hzs.ge (hzs.trans_lt hσL))
  simp only [Fin.sum_univ_three, z0, z1, z2] at e₁ e₂
  have hb : 0 ≤ b := (abs_nonneg _).trans ((abs_le_supNorm3 y 0).trans hy)
  have hj : ∀ j, |(θ₁.2 j - θ₂.2 j) * y j| ≤ η * b := fun j => by
    rw [abs_mul]
    exact mul_le_mul (hl j) ((abs_le_supNorm3 y j).trans hy) (abs_nonneg _) hη
  have h0 : |(θ₁.2 0 - θ₂.2 0) * σ| ≤ η * (L / 2) := by
    rw [abs_mul, abs_of_pos hσ0]
    exact mul_le_mul (hl 0) hσL.le hσ0.le hη
  have k := abs_le.1 h0
  have k0 := abs_le.1 (hj 0)
  have k1 := abs_le.1 (hj 1)
  have k2 := abs_le.1 (hj 2)
  unfold ell
  simp only [Fin.sum_univ_three]
  rw [abs_le]
  constructor <;> linarith [hs.1, hs.2, k.1, k.2, k0.1, k0.2, k1.1, k1.2, k2.1, k2.2]

/-- Off the box the extensions are as close as the affine functions. -/
theorem abs_extCond_sub_le (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c) {γ₁ γ₂ : R3 → ℝ}
    (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) {θ₁ θ₂ : ℝ × R3}
    (k₁ : IsLayer L R C γ₁ θ₁) (k₂ : IsLayer L R C γ₂ θ₂) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ x, supNorm3 x ≤ L / 2 + collarWidth L c C → |ell (θ₁, x) - ell (θ₂, x)| ≤ η) (x : R3)
    (hx : x ∉ boxSetND b3 L) :
    |extCond L c C γ₁ θ₁ x - extCond L c C γ₂ θ₂ x| ≤ 2 * extHigh C * η := by
  have hw := collarWidth_pos hL hc (hc.trans_le ((hb₁ 0).1.trans (hb₁ 0).2))
  have hxR : R < ‖x‖ := by
    by_contra h'
    exact hx (closedBall_subset_boxSetND hRL b3 (mem_closedBall_zero_iff.2 (not_lt.1 h')))
  unfold extCond
  rw [extSqrt_out k₁.eq hxR, extSqrt_out k₂.eq hxR]
  have e1 := glue_mem_ext hL hRL hc hb₁ k₁ x
  have e2 := glue_mem_ext hL hRL hc hb₂ k₂ x
  have e3 := abs_glue_sub_le (a := L / 2 + collarWidth L c C / 2)
    (b := L / 2 + collarWidth L c C) (by linarith) hη h x
  have hm := extLow_pos hc
  rw [sq_sub_sq, abs_mul]
  refine mul_le_mul ?_ e3 (abs_nonneg _) (by linarith)
  rw [abs_le]; constructor <;> linarith

/-- **The data on the larger box.** The gap of the extensions is Hölder in `ε`. -/
theorem ext_gap_le (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c) (hcC : c ≤ C)
    (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 < β) (hβ1 : β ≤ 1) {V_D V_N : Set R3} (hVD : IsOpen V_D)
    (hVN : IsOpen V_N) {p : R3} (hpD : p ∈ V_D) (hpN : p ∈ V_N) (hp : IsBoxBdryPoint L p)
    (hL' : 0 < bigSide L c C) (hc' : 0 < extLow c ^ 2) :
    ∃ K τ : ℝ, 0 ≤ K ∧ 0 < τ ∧ ∀ (γ₁ γ₂ : R3 → ℝ) (h₁ : AffineLayerClass L R c C Λ M β γ₁)
      (h₂ : AffineLayerClass L R c C Λ M β γ₂) (ε : ℝ), 0 < ε → ε ≤ 1 →
      LocalDtNClose hL hc (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N ε →
      ∃ (θ₁ θ₂ : ℝ × R3) (k₁ : IsLayer L R C γ₁ θ₁) (k₂ : IsLayer L R C γ₂ θ₂),
      ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
        |dtnGap hL' hc' (contDiff_extCond hL hRL hc h₁.contDiff h₁.bnd k₁).continuous
            (contDiff_extCond hL hRL hc h₂.contDiff h₂.bnd k₂).continuous
            (extCond_mem hL hRL hc h₁.bnd k₁) (extCond_mem hL hRL hc h₂.bnd k₂)
            (embH1 _ hL' g (hg.of_le (by norm_num))) (embH1 _ hL' h (hh.of_le (by norm_num)))| ≤
          K * ε ^ τ * (‖embH1 _ hL' g (hg.of_le (by norm_num))‖ *
            ‖embH1 _ hL' h (hh.of_le (by norm_num))‖) := by
  have hC : 0 < C := hc.trans_le hcC
  have hw := collarWidth_pos hL hc hC
  obtain ⟨σ, hσ, hσL⟩ := exists_between (max_lt (by linarith : R < L / 2) (by positivity :
    (0 : ℝ) < L / 2))
  have hσR : R < σ := (le_max_left _ _).trans_lt hσ
  have hσ0 : 0 < σ := (le_max_right _ _).trans_lt hσ
  obtain ⟨K₁, hK₁, H₁⟩ := layersClose_of_overlap (R := R) (Λ := Λ) hL hc hcC hΛ hM hβ hβ1 hσL
    hVD hVN hpD hpN hp
  obtain ⟨K₂, τ₂, hK₂, hτ₂, H₂⟩ := full_data_of_overlapping_patches (R := R) (Λ := Λ) hL hRL hc
    hcC hΛ hM hβ hβ1 hVD hVN hpD hpN hp
  set w := collarWidth L c C with hw_def
  have hX : 0 < extHigh C := by unfold extHigh; positivity
  set D := 2 * extHigh C * ((1 + L / 2 + 3 * (L / 2 + w)) * K₁) with hD
  have hD0 : 0 ≤ D := by positivity
  set t := liftConst (bigSide L c C) (extLow c ^ 2) (extHigh C ^ 2) ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have hτ₁ : 0 < β / (1 + β) := by positivity
  refine ⟨(K₂ + 3 * D) * t, min (β / (1 + β)) τ₂, by positivity, lt_min hτ₁ hτ₂,
    fun γ₁ γ₂ h₁ h₂ ε hε hε1 hdata => ?_⟩
  obtain ⟨θ₁, k₁, l₁⟩ := exists_isLayer hL hc hσR hσL h₁
  obtain ⟨θ₂, k₂, l₂⟩ := exists_isLayer hL hc hσR hσL h₂
  refine ⟨θ₁, θ₂, k₁, k₂, fun g h hg hh => ?_⟩
  have hcl := H₁ γ₁ γ₂ h₁ h₂ _ _ _ _ _ _ l₁ l₂ ε hε hε1 hdata
  set η := K₁ * ε ^ (β / (1 + β)) with hη
  have hη0 : 0 ≤ η := by positivity
  have hell := fun y (hy : supNorm3 y ≤ L / 2 + w) => abs_ell_sub_le hσ0 hσL hη0 l₁ l₂ hcl y hy
  have hout := abs_extCond_sub_le hL hRL hc h₁.bnd h₂.bnd k₁ k₂
    (mul_nonneg (by positivity) hη0) hell
  have hLL : L < bigSide L c C := by unfold bigSide; linarith
  have hin : ∀ (γ : R3 → ℝ) (_ : ∀ x, c ≤ γ x ∧ γ x ≤ C) (θ : ℝ × R3), ∀ x ∈ boxSetND b3 L,
      extCond L c C γ θ x = γ x := fun γ hb θ x hx =>
    extCond_eq hL hc hb θ (mem_closedBox_of_mem_box hx)
  refine (abs_dtnGap_le_of_smaller_box hL hL' hLL hc hc' h₁.contDiff.continuous
    h₂.contDiff.continuous (contDiff_extCond hL hRL hc h₁.contDiff h₁.bnd k₁).continuous
    (contDiff_extCond hL hRL hc h₂.contDiff h₂.bnd k₂).continuous h₁.bnd h₂.bnd
    (extCond_mem hL hRL hc h₁.bnd k₁) (extCond_mem hL hRL hc h₂.bnd k₂) (hin γ₁ h₁.bnd θ₁)
    (hin γ₂ h₂.bnd θ₂) (B := K₂ * ε ^ τ₂) (by positivity)
    (mul_nonneg (by positivity) (mul_nonneg (by positivity) hη0)) hout
    (fun g h hg2 hh2 _ _ => H₂ γ₁ γ₂ h₁ h₂ ε hε hε1 hdata g h hg2 hh2) hg hh _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have p1 : ε ^ (β / (1 + β)) ≤ ε ^ min (β / (1 + β)) τ₂ :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1 (min_le_left _ _)
  have p2 : ε ^ τ₂ ≤ ε ^ min (β / (1 + β)) τ₂ :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1 (min_le_right _ _)
  have q1 := mul_le_mul_of_nonneg_left p1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hD0)
  have q2 := mul_le_mul_of_nonneg_left p2 hK₂
  calc _ = (K₂ * ε ^ τ₂ + 3 * D * ε ^ (β / (1 + β))) * t := by rw [hη, hD]; ring
    _ ≤ (K₂ * ε ^ min (β / (1 + β)) τ₂ + 3 * D * ε ^ min (β / (1 + β)) τ₂) * t :=
      mul_le_mul_of_nonneg_right (add_le_add q2 q1) ht0
    _ = _ := by ring

/-- **Logarithmic stability of 3D Calderón from overlapping patches across an unknown affine
layer.** Let `√γ₁` and `√γ₂` be affine in the box off `B̄(0, R)`, `2R < L`, with unknown and
possibly different coefficients. Let `V_D` (inputs) and `V_N` (outputs) be open sets, as small as
one likes, that share a boundary point `p` of the box (faces, edges and corners are allowed).
There are `K` and `ε₀ > 0`, depending only on the patches and on the class, such that data on the
patches that agree up to `ε < ε₀` give, at every point of the closed box,
`|γ₁ x - γ₂ x| ≤ K (log (1/ε))^{-2κ/5}`, `κ = 2α/(2α+3)`. -/
theorem affine_layer_log_stability_3D (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c) (hcC : c ≤ C)
    (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 < β) (hβ1 : β ≤ 1) (hN : 0 ≤ N) (hα : 0 < α)
    {V_D V_N : Set R3} (hVD : IsOpen V_D) (hVN : IsOpen V_N) {p : R3} (hpD : p ∈ V_D)
    (hpN : p ∈ V_N) (hp : IsBoxBdryPoint L p) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ (γ₁ γ₂ : R3 → ℝ)
      (h₁ : AffineAprioriClass L R c C Λ M β N α S_H γ₁)
      (h₂ : AffineAprioriClass L R c C Λ M β N α S_H γ₂) (ε : ℝ), 0 < ε → ε < ε₀ →
      LocalDtNClose hL hc (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N ε →
      ∀ x ∈ closedBox L,
        |γ₁ x - γ₂ x| ≤ K * Real.log (1 / ε) ^ (-(2 / 5 * (2 * α / (2 * α + 3)))) := by
  have hC : 0 < C := hc.trans_le hcC
  have hw := collarWidth_pos hL hc hC
  have hL' : 0 < bigSide L c C := by unfold bigSide; positivity
  have hc' : 0 < extLow c ^ 2 := pow_pos (extLow_pos hc) 2
  have hcC' : extLow c ^ 2 ≤ extHigh C ^ 2 := by
    refine pow_le_pow_left₀ (extLow_pos hc).le ((min_le_left _ _).trans ?_) 2
    unfold extHigh; linarith [Real.sqrt_nonneg C]
  obtain ⟨K₀, τ, hK₀, hτ, HG⟩ := ext_gap_le (R := R) (Λ := Λ) hL hRL hc hcC hΛ hM hβ hβ1 hVD hVN
    hpD hpN hp hL' hc'
  obtain ⟨M₁, N', S', hM₁, hN', hS', HA⟩ := exists_aprioriClass (M := M) (β := β) (S_H := S_H)
    hL hRL hc hcC hΛ hN hα
  set r := 2 * (L / 2 + collarWidth L c C) with hr_def
  have hr : 0 < r := by positivity
  have hrL : 2 * r < bigSide L c C := by unfold bigSide; linarith
  set D := 4 * (K₀ + 1) with hD_def
  have hD : 0 < D := by positivity
  set κ := 2 * α / (2 * α + 3) with hκ_def
  have hκ : 0 < κ := by positivity
  set E := endToEndCalderonLogConst3D (bigSide L c C) (extLow c ^ 2) (extHigh C ^ 2) M₁ N' S'
    with hE_def
  have hE : 0 ≤ E := by rw [hE_def]; unfold endToEndCalderonLogConst3D; positivity
  have t2 : Tendsto (fun ε : ℝ => 1 / (D * ε ^ τ)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := (tendsto_rpow_zero hτ).const_mul D
      rwa [mul_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hD (Real.rpow_pos_of_pos hε _)
  obtain ⟨ε₁, hε₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((t2.eventually_ge_atTop (max (Real.exp (8 * bigSide L c C))
      (max (Real.exp (16 * bigSide L c C ^ 2 * N' / Real.pi))
        (Real.exp ((32 * Real.pi * bigSide L c C) ^ ((2 * α + 3) / (2 * α + 1))))))).and
      (eventually_log_inv_ge hD hτ))
  have hε₁ : 0 < ε₁ := hε₁
  set G := (8 * (6 * M₁ + 1) ^ 3) ^ (1 / 5 : ℝ) with hG
  have hG0 : 0 < G := by positivity
  have hτκ : 0 < (τ / 2) ^ (-κ) := Real.rpow_pos_of_pos (half_pos hτ) _
  refine ⟨G * ((E + 1) * (τ / 2) ^ (-κ)) ^ (2 / 5 : ℝ), min ε₁ 1, by positivity,
    lt_min hε₁ one_pos, min_le_right _ _, fun γ₁ γ₂ h₁ h₂ ε hε hεlt hdata x hx => ?_⟩
  obtain ⟨e1, e2⟩ := hsub ⟨hε, hεlt.trans_le (min_le_left _ _)⟩
  have hε1 : ε < 1 := hεlt.trans_le (min_le_right _ _)
  obtain ⟨θ₁, θ₂, k₁, k₂, hgap⟩ := HG γ₁ γ₂ h₁.toAffineLayerClass h₂.toAffineLayerClass ε hε
    hε1.le hdata
  have a₁ := HA γ₁ h₁ θ₁ k₁
  have a₂ := HA γ₂ h₂ θ₂ k₂
  have hετ : 0 < ε ^ τ := Real.rpow_pos_of_pos hε _
  have hmain := calderon_end_to_end_log_stability_3D_H1 measurableSet_closedBall hr
    subset_rfl hrL hc' hcC' hM₁ hN' hα hS' (mul_pos hD hετ) e1 a₁.contDiff a₂.contDiff
    (fun x => hc'.trans_le (a₁.bnd x).1) (fun x => hc'.trans_le (a₂.bnd x).1) a₁.supp a₂.supp
    a₁.bnd a₂.bnd a₁.grad a₂.grad a₁.pot a₂.pot a₁.sob_int a₁.sob_le a₂.sob_int a₂.sob_le
    (fun hg₁ hg₂ => by
      have e : D * ε ^ τ = 4 * ((K₀ + 1) * ε ^ τ) := by rw [hD_def]; ring
      rw [e]
      refine norm_weakIsoDtNPairingC_sub_le_of_real_C2 hL' hc' a₁.contDiff.continuous
        a₂.contDiff.continuous a₁.bnd a₂.bnd (by positivity) (fun g h hg hh => ?_) hg₁ hg₂
      rw [AffineLayerFullData3D.boxNorm_eq_norm, AffineLayerFullData3D.boxNorm_eq_norm, mul_assoc]
      refine (hgap g h hg hh).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul_of_nonneg_right (by linarith) hετ.le)
  have hl : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε hε1)
  have hmono : Real.log (1 / (D * ε ^ τ)) ^ (-κ) ≤ (τ / 2 * Real.log (1 / ε)) ^ (-κ) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos (half_pos hτ) hl) e2 (by linarith)
  rw [Real.mul_rpow (half_pos hτ).le hl.le] at hmono
  have hlκ : 0 < Real.log (1 / ε) ^ (-κ) := Real.rpow_pos_of_pos hl _
  have hB := hmain.trans ((mul_le_mul_of_nonneg_left hmono hE).trans
    (mul_le_mul_of_nonneg_right (by linarith : E ≤ E + 1) (mul_pos hτκ hlκ).le))
  have hpt := abs_sub_le_of_sqrt_le a₁ a₂ hM₁ subset_rfl hrL hB x
  rw [extCond_eq hL hc h₁.bnd θ₁ hx, extCond_eq hL hc h₂.bnd θ₂ hx, ← mul_assoc (E + 1),
    Real.mul_rpow (by positivity) hlκ.le, ← Real.rpow_mul hl.le, ← mul_assoc] at hpt
  convert hpt using 3
  ring

/-- **Uniqueness.** Exact agreement of the data on two overlapping patches gives `γ₁ = γ₂` in the
closed box, although the affine layer is not known. -/
theorem eq_of_overlapping_patches (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c) (hcC : c ≤ C)
    (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 < β) (hβ1 : β ≤ 1) (hN : 0 ≤ N) (hα : 0 < α)
    {V_D V_N : Set R3} (hVD : IsOpen V_D) (hVN : IsOpen V_N) {p : R3} (hpD : p ∈ V_D)
    (hpN : p ∈ V_N) (hp : IsBoxBdryPoint L p) {γ₁ γ₂ : R3 → ℝ}
    (h₁ : AffineAprioriClass L R c C Λ M β N α S_H γ₁)
    (h₂ : AffineAprioriClass L R c C Λ M β N α S_H γ₂)
    (hdata : LocalDtNClose hL hc (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N 0) : ∀ x ∈ closedBox L, γ₁ x = γ₂ x := by
  obtain ⟨K, ε₀, _, hε₀, _, H⟩ := affine_layer_log_stability_3D (S_H := S_H) hL hRL hc hcC hΛ hM
    hβ hβ1 hN hα hVD hVN hpD hpN hp
  intro x hx
  have hμ : 0 < 2 / 5 * (2 * α / (2 * α + 3)) := by positivity
  have hlim := ((tendsto_rpow_neg_atTop hμ).comp tendsto_log_inv).const_mul K
  rw [mul_zero] at hlim
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto hlim ?_))
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  exact H γ₁ γ₂ h₁ h₂ ε hε.1 hε.2 (localDtNClose_le hdata hε.1.le) x hx

/-- The class contains a conductivity that is not constant in the layer: `√γ = 4L + x₀` in the
whole closed box, with potential `0`. -/
theorem affineAprioriClass_witness (hL : 0 < L) (hRL : 2 * R < L) (hN : 0 ≤ N) :
    ∃ γ : R3 → ℝ, AffineAprioriClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 N α S_H γ ∧
      ∀ x ∈ closedBox L, √(γ x) = 4 * L + x 0 := by
  obtain ⟨γ, h, hγ⟩ := affineLayerClass_witness (R := R) hL
  have h0 : ∀ x ∈ closedBall (0 : R3) R, liouvillePotentialReal γ x = 0 := fun x hx => by
    have hlt : supNorm3 x < L / 2 :=
      (supNorm3_le_norm x).trans_lt (by linarith [mem_closedBall_zero_iff.1 hx])
    have e : realCondSqrt γ =ᶠ[𝓝 x]
        fun y => (ell ((4 * L, EuclideanSpace.single 0 1), y) : ℂ) := by
      filter_upwards [(isOpen_lt continuous_supNorm3 continuous_const).mem_nhds hlt] with y hy
      unfold realCondSqrt
      rw [hγ y (mem_closedBox_iff.2 (le_of_lt hy))]
      simp [ell]
    unfold liouvillePotentialReal liouvillePotential
    rw [(laplacian_congr_nhds e).eq_of_nhds, laplacian_ell, zero_div]
  have hi : (closedBall (0 : R3) R).indicator (liouvillePotentialReal γ) = fun _ => 0 := by
    funext x
    by_cases hx : x ∈ closedBall (0 : R3) R
    · rw [indicator_of_mem hx, h0 x hx]
    · rw [indicator_of_notMem hx]
  have hz : (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 ((closedBall (0 : R3) R).indicator (liouvillePotentialReal γ)) ζ‖ ^ 2) = fun _ => 0 := by
    funext ζ
    rw [hi, Real.fourier_eq]
    simp
  refine ⟨γ, ⟨h, fun x hx => by rw [h0 x hx, norm_zero]; exact hN, ?_, ?_⟩, hγ⟩
  · rw [hz]; exact integrable_zero _ _ _
  · rw [hz, integral_zero]; exact sq_nonneg _

end Main

end MathlibExt.Analysis.Scattering.AffineLayerLogStability3D
