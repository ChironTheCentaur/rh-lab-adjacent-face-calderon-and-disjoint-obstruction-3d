/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D
public import MathlibExt.Analysis.Scattering.CoreEnergyDuality3D

/-!
# Adjacent-face Calderón: from the data to the edge-kernel bound (AH106a P6, step A)

Part 1: tools.

* `weakAnisoDtNPairing_bounds_indep`: the DtN pairing does not depend on the ellipticity
  constants used to build it.
* `hasSameBdryTraceR_of_bdry`: equal traces from pointwise equality on boundary points.
* `exists_abs_lapR_liftS_le_edge`, `exists_abs_interior_liftS_le_edge`: the step-3b bounds of
  `EdgeDtNKernel3D` for face patches that touch the edge (`w.1 ≤ L/2` instead of `< L/2`). This
  is what makes the constant of step A uniform up to the edge, which step C needs.
* `refSqrt`: a global smooth reference root equal to `a + l · x` on the closed box.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D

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

/-! ## The pairing does not see the ellipticity constants -/

section Indep

theorem weakAnisoDirichletLift_bounds_indep {L c C c' C' : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hc' : 0 < c') {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c C A) (hE' : IsAnisoElliptic c' C' A) (g : H1Box3 L) :
    weakAnisoDirichletLift hL hc hA hE g = weakAnisoDirichletLift hL hc' hA hE' g :=
  weakAnisoDirichletLift_unique hL hc' hA hE' (weakAnisoDirichletLift_sub_mem hL hc hA hE g)
    (weakAnisoDirichletLift_harmonic hL hc hA hE g)

theorem weakAnisoDtNPairing_bounds_indep {L c C c' C' : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hc' : 0 < c') {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c C A) (hE' : IsAnisoElliptic c' C' A) (g h : H1Box3 L) :
    weakAnisoDtNPairing hL hc hA hE g h = weakAnisoDtNPairing hL hc' hA hE' g h := by
  unfold weakAnisoDtNPairing
  rw [weakAnisoDirichletLift_bounds_indep hL hc hc' hA hE hE']

end Indep

/-! ## Traces from boundary points -/

section Trace

theorem isBoxBdryPoint_boxPoint {L : ℝ} (j : Fin 3) {t : ℝ} (ht : |t| = L / 2)
    {y : Fin 2 → ℝ} (hy : y ∈ boxCube 2 L) : IsBoxBdryPoint L (boxPoint b3 j t y) := by
  have hyb : ∀ i, |y i| ≤ L / 2 := fun i => by
    have := hy i (Set.mem_univ _)
    exact abs_le.2 ⟨by linarith [this.1], this.2⟩
  refine ⟨fun k => ?_, j, by rw [boxPoint_coord, Fin.insertNth_apply_same, ht]⟩
  rw [boxPoint_coord]
  rcases eq_or_ne k j with rfl | hk
  · rw [Fin.insertNth_apply_same, ht]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
    rw [Fin.insertNth_apply_succAbove]
    exact hyb i

theorem hasSameBdryTraceR_of_bdry {L : ℝ} (hL : 0 < L) {u v : R3 → ℝ}
    (h : ∀ x, IsBoxBdryPoint L x → u x = v x) : HasSameBdryTraceR L u v := by
  have h2 : 0 < L / 2 := half_pos hL
  intro j y hy
  exact ⟨h _ (isBoxBdryPoint_boxPoint j (abs_of_pos h2) hy),
    h _ (isBoxBdryPoint_boxPoint j (by rw [neg_div, abs_neg, abs_of_pos h2]) hy)⟩

/-- Pairings agree for `C²` data with equal boundary values. -/
theorem weakAnisoDtNPairing_congr_bdry {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) {u u' v v' : R3 → ℝ} (hu : ContDiff ℝ 2 u)
    (hu' : ContDiff ℝ 2 u') (hv : ContDiff ℝ 2 v) (hv' : ContDiff ℝ 2 v')
    (huu : ∀ x, IsBoxBdryPoint L x → u x = u' x) (hvv : ∀ x, IsBoxBdryPoint L x → v x = v' x) :
    weakAnisoDtNPairing hL hc_min hA hE (embH1 L hL u (hu.of_le (by norm_num)))
        (embH1 L hL v (hv.of_le (by norm_num))) =
      weakAnisoDtNPairing hL hc_min hA hE (embH1 L hL u' (hu'.of_le (by norm_num)))
        (embH1 L hL v' (hv'.of_le (by norm_num))) :=
  weakAnisoDtNPairing_congr_trace hL hc_min hA hE
    (embH1_sub_mem_H10Box3_of_sameBdryTrace hL hu hu' (hasSameBdryTraceR_of_bdry hL huu))
    (embH1_sub_mem_H10Box3_of_sameBdryTrace hL hv hv' (hasSameBdryTraceR_of_bdry hL hvv))

end Trace

/-! ## Layers: weakening, and a global reference root -/

section Ref

variable {L σ m A : ℝ} {γ s : R3 → ℝ} {a : ℝ} {l : Fin 3 → ℝ}

theorem affineLayer_mono (h : AffineLayer L σ m A γ s a l) {σ' m' A' : ℝ} (hσ : σ ≤ σ')
    (hm : m' ≤ m) (hA : A ≤ A') : AffineLayer L σ' m' A' γ s a l where
  contDiff := h.contDiff
  sq := h.sq
  bnd x := ⟨hm.trans (h.bnd x).1, (h.bnd x).2.trans hA⟩
  eq x h1 h2 := h.eq x (hσ.trans h1) h2
  grad x h1 h2 := h.grad x (hσ.trans h1) h2
  slope j := (h.slope j).trans hA

theorem isOpen_supNorm3_lt (r : ℝ) : IsOpen {x : R3 | supNorm3 x < r} := by
  have hc : Continuous supNorm3 := by
    unfold supNorm3
    fun_prop
  exact isOpen_lt hc continuous_const

/-- On the closed box an affine layer's affine function takes values in `[m, A]`: write `x` as a
convex combination of two boundary points on the line through `x` in the `x₀` direction. -/
theorem affineFn_mem_of_layer (hL : 0 < L) (h : AffineLayer L σ m A γ s a l) (hσL : σ ≤ L / 2)
    {x : R3} (hx : supNorm3 x ≤ L / 2) : m ≤ affineFn a l x ∧ affineFn a l x ≤ A := by
  have hxi : ∀ i, |x i| ≤ L / 2 := fun i => (abs_le_supNorm3 x i).trans hx
  set e := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  set p := x + (L / 2 - x 0) • e
  set q := x + (-L / 2 - x 0) • e
  have hp0 : p 0 = L / 2 := by simp [p, e]
  have hq0 : q 0 = -L / 2 := by simp [q, e]
  have hpj : ∀ j, j ≠ 0 → p j = x j := fun j hj => by simp [p, e, hj]
  have hqj : ∀ j, j ≠ 0 → q j = x j := fun j hj => by simp [q, e, hj]
  have h2 : 0 < L / 2 := half_pos hL
  have hpb : IsBoxBdryPoint L p := by
    refine ⟨fun k => ?_, 0, by rw [hp0, abs_of_pos h2]⟩
    by_cases hk : k = 0
    · subst hk; rw [hp0, abs_of_pos h2]
    · rw [hpj k hk]; exact hxi k
  have hqb : IsBoxBdryPoint L q := by
    refine ⟨fun k => ?_, 0, by rw [hq0, neg_div, abs_neg, abs_of_pos h2]⟩
    by_cases hk : k = 0
    · subst hk; rw [hq0, neg_div, abs_neg, abs_of_pos h2]
    · rw [hqj k hk]; exact hxi k
  have hsp := affineLayer_eq_affineFn h hσL hpb
  have hsq := affineLayer_eq_affineFn h hσL hqb
  have hfp : affineFn a l p = affineFn a l x + (L / 2 - x 0) * l 0 := by
    rw [affineFn_add_smul]; simp [e]
  have hfq : affineFn a l q = affineFn a l x + (-L / 2 - x 0) * l 0 := by
    rw [affineFn_add_smul]; simp [e]
  have bp := h.bnd p
  have bq := h.bnd q
  rw [hsp, hfp] at bp
  rw [hsq, hfq] at bq
  have hx0 := abs_le.1 (hxi 0)
  -- `x` is the convex combination `t p + (1 - t) q`, `t = (x₀ + L/2)/L`
  have key : affineFn a l x = ((x 0 + L / 2) / L) * (affineFn a l x + (L / 2 - x 0) * l 0) +
      (1 - (x 0 + L / 2) / L) * (affineFn a l x + (-L / 2 - x 0) * l 0) := by
    field_simp
    ring
  have ht0 : 0 ≤ (x 0 + L / 2) / L := div_nonneg (by linarith) hL.le
  have ht1 : (x 0 + L / 2) / L ≤ 1 := by rw [div_le_one hL]; linarith
  constructor
  · rw [key]; nlinarith
  · rw [key]; nlinarith

/-- The smooth bump equal to `1` on `[m, A]` used to clip the affine root. -/
def refBump (m A : ℝ) (hm : 0 < m) (hmA : m ≤ A) : ContDiffBump ((m + A) / 2) :=
  ⟨(A - m) / 2 + m / 4, (A - m) / 2 + m / 2, by linarith, by linarith⟩

/-- `Φ(t) = b(t) t + (1 - b(t)) m`: the identity on `[m, A]`, with values in `[m/2, A + m/2]`. -/
def refPhi (m A : ℝ) (hm : 0 < m) (hmA : m ≤ A) (t : ℝ) : ℝ :=
  refBump m A hm hmA t * t + (1 - refBump m A hm hmA t) * m

theorem contDiff_refPhi (m A : ℝ) (hm : 0 < m) (hmA : m ≤ A) :
    ContDiff ℝ ∞ (refPhi m A hm hmA) := by
  have hb : ContDiff ℝ ∞ (fun t => refBump m A hm hmA t) := (refBump m A hm hmA).contDiff
  unfold refPhi
  exact (hb.mul contDiff_id).add ((contDiff_const.sub hb).mul contDiff_const)

theorem refPhi_eq (m A : ℝ) (hm : 0 < m) (hmA : m ≤ A) {t : ℝ} (ht : m ≤ t ∧ t ≤ A) :
    refPhi m A hm hmA t = t := by
  have h1 : refBump m A hm hmA t = 1 := by
    refine (refBump m A hm hmA).one_of_mem_closedBall ?_
    rw [mem_closedBall, Real.dist_eq, abs_le]
    simp only [refBump]
    constructor <;> linarith [ht.1, ht.2]
  simp [refPhi, h1]

theorem refPhi_bnd (m A : ℝ) (hm : 0 < m) (hmA : m ≤ A) (t : ℝ) :
    m / 2 ≤ refPhi m A hm hmA t ∧ refPhi m A hm hmA t ≤ A + m / 2 := by
  set b := refBump m A hm hmA
  have h0 : 0 ≤ b t := b.nonneg
  have h1 : b t ≤ 1 := b.le_one
  have hv : refPhi m A hm hmA t = m + b t * (t - m) := by simp only [refPhi, b]; ring
  by_cases hbt : b t = 0
  · rw [hv, hbt]; constructor <;> linarith
  have hts : t ∈ ball ((m + A) / 2) ((A - m) / 2 + m / 2) := by
    have : t ∈ Function.support b := hbt
    rwa [b.support_eq] at this
  rw [mem_ball, Real.dist_eq, abs_lt] at hts
  rw [hv]
  rcases le_total m t with hmt | htm
  · constructor <;> nlinarith
  · constructor <;> nlinarith

/-- **The reference root**: `Φ ∘ (a + l · x)`. -/
def refSqrt (m A : ℝ) (hm : 0 < m) (hmA : m ≤ A) (a : ℝ) (l : Fin 3 → ℝ) (x : R3) : ℝ :=
  refPhi m A hm hmA (affineFn a l x)

theorem contDiff_affineFn (a : ℝ) (l : Fin 3 → ℝ) : ContDiff ℝ ∞ (affineFn a l) :=
  contDiff_affineFun a l

theorem contDiff_refSqrt (m A : ℝ) (hm : 0 < m) (hmA : m ≤ A) (a : ℝ) (l : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (refSqrt m A hm hmA a l) :=
  (contDiff_refPhi m A hm hmA).comp (contDiff_affineFn a l)

theorem refSqrt_bnd (m A : ℝ) (hm : 0 < m) (hmA : m ≤ A) (a : ℝ) (l : Fin 3 → ℝ) (x : R3) :
    m / 2 ≤ refSqrt m A hm hmA a l x ∧ refSqrt m A hm hmA a l x ≤ A + m / 2 :=
  refPhi_bnd m A hm hmA _

theorem le_of_layer (h : AffineLayer L σ m A γ s a l) : m ≤ A :=
  (h.bnd 0).1.trans (h.bnd 0).2

/-- On the closed box the reference root is the affine function. -/
theorem refSqrt_eq (hL : 0 < L) (h : AffineLayer L σ m A γ s a l) (hσL : σ ≤ L / 2)
    (hm : 0 < m) {x : R3} (hx : supNorm3 x ≤ L / 2) :
    refSqrt m A hm (le_of_layer h) a l x = affineFn a l x :=
  refPhi_eq m A hm _ (affineFn_mem_of_layer hL h hσL hx)

/-- **The reference layer**: `σ₀ = refSqrt` is an affine layer of width `0` for `σ₀²`, with the
bounds `m/2`, `A + m`. -/
theorem refSqrt_layer (hL : 0 < L) (h : AffineLayer L σ m A γ s a l) (hσL : σ ≤ L / 2)
    (hm : 0 < m) :
    AffineLayer L 0 (m / 2) (A + m) (fun x => refSqrt m A hm (le_of_layer h) a l x ^ 2)
      (refSqrt m A hm (le_of_layer h) a l) a l where
  contDiff := (contDiff_refSqrt m A hm _ a l).of_le (by simp)
  sq _ := rfl
  bnd x := ⟨(refSqrt_bnd m A hm _ a l x).1, (refSqrt_bnd m A hm _ a l x).2.trans (by linarith)⟩
  eq x _ hx := refSqrt_eq hL h hσL hm hx
  grad x _ hx j := by
    have hev : refSqrt m A hm (le_of_layer h) a l =ᶠ[𝓝 x] affineFun a l := by
      filter_upwards [(isOpen_supNorm3_lt (L / 2)).mem_nhds hx] with y hy
      exact refSqrt_eq hL h hσL hm (le_of_lt hy)
    unfold gradVec
    rw [hev.fderiv_eq]
    exact gradVec_affineFun a l x j
  slope j := (h.slope j).trans (by linarith)

end Ref

/-! ## The edge geometry: patch, cut-offs -/

section Geom

variable {L z ρ : ℝ}

/-- The edge point `(L/2, L/2, z)`. -/
def edgePt (L z : ℝ) : R3 := facePt (L / 2) (L / 2, z)

@[simp] theorem edgePt_zero (L z : ℝ) : edgePt L z 0 = L / 2 := by simp [edgePt]
@[simp] theorem edgePt_one (L z : ℝ) : edgePt L z 1 = L / 2 := by simp [edgePt]
@[simp] theorem edgePt_two (L z : ℝ) : edgePt L z 2 = z := by simp [edgePt]

theorem swap01_edgePt (L z : ℝ) : swap01 (edgePt L z) = edgePt L z := by
  ext i
  fin_cases i <;> simp [swap01_apply, Equiv.swap_apply_of_ne_of_ne]

theorem norm_swap01_sub_edgePt (L z : ℝ) (x : R3) :
    ‖swap01 x - edgePt L z‖ = ‖x - edgePt L z‖ := by
  conv_lhs => rw [← swap01_edgePt L z, ← map_sub]
  exact LinearIsometryEquiv.norm_map _ _

theorem abs_coord_le_norm (v : R3) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le v i

theorem norm_le_sum_abs3 (v : R3) : ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2), sq_abs (v 0), sq_abs (v 1),
    sq_abs (v 2), mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)),
    mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 2)),
    mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2))]

/-- The face patch `[L/2 - 2ρ, L/2] × [z - 2ρ, z + 2ρ]`, touching the edge. -/
def patch (L z ρ : ℝ) : Set (ℝ × ℝ) := Icc (L / 2 - 2 * ρ) (L / 2) ×ˢ Icc (z - 2 * ρ) (z + 2 * ρ)

theorem isCompact_patch (L z ρ : ℝ) : IsCompact (patch L z ρ) := isCompact_Icc.prod isCompact_Icc

theorem patch_fst_le {w : ℝ × ℝ} (hw : w ∈ patch L z ρ) : w.1 ≤ L / 2 := hw.1.2

theorem norm_facePt_sub_edgePt_le {w : ℝ × ℝ} (hρ : 0 < ρ) (hw : w ∈ patch L z ρ) :
    ‖facePt (L / 2) w - edgePt L z‖ ≤ 4 * ρ := by
  refine (norm_le_sum_abs3 _).trans ?_
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  simp only [PiLp.sub_apply, facePt_zero, edgePt_zero, facePt_one, edgePt_one, sub_self,
    abs_zero, add_zero, facePt_two, edgePt_two]
  have e1 : |w.1 - L / 2| ≤ 2 * ρ := abs_le.2 ⟨by linarith, by linarith⟩
  have e2 : |w.2 - z| ≤ 2 * ρ := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- The small cut-off: `1` within `6ρ` of the edge point, `0` beyond `7ρ`. -/
def bumpS (L z ρ : ℝ) (hρ : 0 < ρ) : ContDiffBump (edgePt L z) :=
  ⟨6 * ρ, 7 * ρ, by positivity, by linarith⟩

/-- The big cut-off: `1` within `8ρ` of the edge point, `0` beyond `9ρ`. -/
def bumpB (L z ρ : ℝ) (hρ : 0 < ρ) : ContDiffBump (edgePt L z) :=
  ⟨8 * ρ, 9 * ρ, by positivity, by linarith⟩

theorem bump_eq_one {b : ContDiffBump (edgePt L z)} {x : R3} (hx : ‖x - edgePt L z‖ ≤ b.rIn) :
    b x = 1 :=
  b.one_of_mem_closedBall (by rw [mem_closedBall, dist_eq_norm]; exact hx)

theorem norm_lt_of_bump_ne {b : ContDiffBump (edgePt L z)} {x : R3} (hx : b x ≠ 0) :
    ‖x - edgePt L z‖ < b.rOut := by
  have : x ∈ Function.support b := hx
  rw [b.support_eq, mem_ball, dist_eq_norm] at this
  exact this

theorem bump_eventuallyEq_one {b : ContDiffBump (edgePt L z)} {x : R3}
    (hx : ‖x - edgePt L z‖ < b.rIn) : (b : R3 → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
  have h := b.eventuallyEq_one_of_mem_ball (x := x) (by rw [mem_ball, dist_eq_norm]; exact hx)
  exact h

/-- A cut-off within `9ρ` of the edge point vanishes off a neighbourhood of the four faces other
than the two adjacent ones. -/
theorem bump_bd (hρz : 9 * ρ ≤ L / 2 - |z|) {b : ContDiffBump (edgePt L z)} (hb : b.rOut ≤ 9 * ρ)
    (x : R3) (hx : b x ≠ 0) : -L / 2 < x 0 ∧ -L / 2 < x 1 ∧ -L / 2 < x 2 ∧ x 2 < L / 2 := by
  have hn := (norm_lt_of_bump_ne hx).trans_le hb
  have h0 := (abs_coord_le_norm (x - edgePt L z) 0).trans_lt hn
  have h1 := (abs_coord_le_norm (x - edgePt L z) 1).trans_lt hn
  have h2 := (abs_coord_le_norm (x - edgePt L z) 2).trans_lt hn
  simp only [PiLp.sub_apply, edgePt_zero, edgePt_one, edgePt_two] at h0 h1 h2
  have hz := abs_nonneg z
  have hz1 := le_abs_self z
  have hz2 := neg_abs_le z
  obtain ⟨a0, -⟩ := abs_lt.1 h0
  obtain ⟨a1, -⟩ := abs_lt.1 h1
  obtain ⟨a2, b2⟩ := abs_lt.1 h2
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem bump_one_near (hρ : 0 < ρ) {b : ContDiffBump (edgePt L z)} (hb : 5 * ρ ≤ b.rIn) :
    ∀ y, ∀ w ∈ patch L z ρ, ‖y - facePt (L / 2) w‖ < ρ → b y = 1 := by
  intro y w hw hy
  refine bump_eq_one ?_
  have := norm_sub_le_norm_sub_add_norm_sub y (facePt (L / 2) w) (edgePt L z)
  linarith [norm_facePt_sub_edgePt_le hρ hw]

/-- A cut-off within `9ρ` of the edge point vanishes on a face point far from the edge. -/
theorem bump_eq_zero_of_coord {b : ContDiffBump (edgePt L z)} {x : R3} (i : Fin 3)
    (hi : b.rOut ≤ |x i - edgePt L z i|) : b x = 0 := by
  by_contra h
  have := (abs_coord_le_norm (x - edgePt L z) i).trans_lt (norm_lt_of_bump_ne h)
  simp only [PiLp.sub_apply] at this
  linarith

end Geom

/-! ## The step-3b bounds for patches touching the edge -/

section Edge

open MathlibExt.Analysis.PDE.CoordReflectWeyl

/-- **`exists_abs_lapR_liftS_le` up to the edge.** Same statement with `w.1 ≤ L/2` on the patch:
the image pole `ρ(w)` can only meet the closed box when `w.1 = L/2`, and then it is the pole
itself, which is `δ` away. -/
theorem exists_abs_lapR_liftS_le_edge {L δ : ℝ} {k : Set (ℝ × ℝ)} (hk : IsCompact k)
    (hkc : ∀ w ∈ k, w.1 ≤ L / 2) (hδ : 0 < δ) {ψ : R3 → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ1 : ∀ y, ∀ w ∈ k, ‖y - facePt (L / 2) w‖ < δ → ψ y = 1) :
    ∃ M, 0 ≤ M ∧ ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ k → ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ boxSetND b3 L,
        |lapR (liftS (L / 2) (L / 2) s g ψ) x| ≤ M * ∫ w, |g w| := by
  set K : Set R3 := closure (boxSetND b3 L) ∩ {x | ∀ w ∈ k, δ ≤ ‖x - facePt (L / 2) w‖}
  have hKc : IsCompact K := by
    refine (isCompact_closedBox3 L).of_isClosed_subset ?_ ?_
    · refine isClosed_closure.inter ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun w => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop)
    · exact Set.inter_subset_left.trans (closure_minimal (boxSetND_subset_closedBox3 L)
        (isCompact_closedBox3 L).isClosed)
  set C : Set ((ℝ × (ℝ × ℝ)) × R3) := (Set.Icc (0 : ℝ) 1 ×ˢ k) ×ˢ K
  have hCc : IsCompact C := ((isCompact_Icc).prod hk).prod hKc
  have hne : ∀ q ∈ C, q.2 ≠ facePt (L / 2 + q.1.1) q.1.2 ∧
      q.2 ≠ coordReflect 0 (L / 2) (facePt (L / 2 + q.1.1) q.1.2) := by
    rintro ⟨⟨s, w⟩, x⟩ ⟨⟨hs, hw⟩, hxc, hxd⟩
    dsimp only at hs hw hxc hxd ⊢
    obtain ⟨hx0, hx1⟩ := coord_le_of_mem_closure_box hxc
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : x 1 = L / 2 + s := by rw [h]; simp only [facePt_one]
      have hs0 : s = 0 := le_antisymm (by linarith) hs.1
      have := hxd w hw
      rw [h, hs0, add_zero, sub_self, norm_zero] at this
      linarith
    · have h0 : x 0 = 2 * (L / 2) - w.1 := by rw [h, coordReflect_apply_self, facePt_zero]
      have h1 : x 1 = L / 2 + s := by
        rw [h, coordReflect_apply_ne (show (1 : Fin 3) ≠ 0 by decide), facePt_one]
      have h2 : x 2 = w.2 := by
        rw [h, coordReflect_apply_ne (show (2 : Fin 3) ≠ 0 by decide), facePt_two]
      have hs0 : s = 0 := le_antisymm (by linarith) hs.1
      have hw1 : w.1 = L / 2 := le_antisymm (hkc w hw) (by linarith)
      have hz : x - facePt (L / 2) w = 0 := by
        ext i
        fin_cases i <;> simp [h0, h1, h2, hs0, hw1]; ring
      have := hxd w hw
      rw [hz, norm_zero] at this
      linarith
  have hcont : ContinuousOn (fun q : (ℝ × (ℝ × ℝ)) × R3 =>
      Δ (fun y => kerG (L / 2) (L / 2) ψ (q.1, y)) q.2) C := fun q hq =>
    (continuousAt_laplacian_param (contDiffAt_kerG hψ (hne q hq).1 (hne q hq).2)).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hCc.exists_bound_of_continuousOn hcont
  refine ⟨(2 * Real.pi)⁻¹ * max M₀ 0, by positivity, fun g hg hgc hgk s hs x hx => ?_⟩
  have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hx1 := coord_one_le_of_mem_box hx
  have hgI : Integrable (fun w => |g w| * max M₀ 0) :=
    ((hg.continuous.integrable_of_hasCompactSupport hgc).abs).mul_const _
  have hIg : 0 ≤ ∫ w, |g w| := integral_nonneg fun _ => abs_nonneg _
  by_cases hnear : ∃ w ∈ k, ‖x - facePt (L / 2) w‖ < δ
  · obtain ⟨w, hw, hd⟩ := hnear
    have hev : ψ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
        continuous_const).mem_nhds hd] with y hy using hψ1 y w hw hy
    rw [lapR_liftS_eq_zero hs.1 hgc hg hψ hx1 hev, abs_zero]
    positivity
  push Not at hnear
  have hxK : x ∈ K := ⟨subset_closure hx, hnear⟩
  rw [lapR_eq_laplacian ((contDiff_liftS hs.1 hgc hg hψ).of_le (by simp))]
  have hxb : x ∈ belowPoles (L / 2) s := show x 1 < L / 2 + s by linarith [hs.1]
  set F : R3 → ℝ × ℝ → ℝ := fun y w => ψ y * poissonIntegrand (L / 2) (L / 2) s g y w
  have hF : ContDiffOn ℝ ∞ (Function.uncurry F) (belowPoles (L / 2) s ×ˢ tsupport g) :=
    (hψ.comp contDiff_fst).contDiffOn.mul (contDiffOn_poissonIntegrand _ _ _ hg _)
  have hev : liftS (L / 2) (L / 2) s g ψ =ᶠ[𝓝 x]
      ((2 * Real.pi)⁻¹ • fun y => ∫ w in tsupport g, F y w) := by
    filter_upwards [cutS_eventuallyEq_one hs.1 (show x 1 < L / 2 + s / 4 by linarith [hs.1])]
      with y h2
    simp only [liftS, Pi.smul_apply, smul_eq_mul, F]
    rw [h2, edgePoisson_eq_setIntegral, integral_const_mul]; ring
  have hU := contDiffOn_param_integral (isOpen_belowPoles (L / 2) s) hgc hF
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds, InnerProductSpace.laplacian_smul _
    ((hU.contDiffAt ((isOpen_belowPoles (L / 2) s).mem_nhds hxb)).of_le (by simp)),
    laplacian_param_integral (isOpen_belowPoles (L / 2) s) hgc hF hxb]
  have hpt : ∀ w ∈ tsupport g, Δ (fun y => F y w) x =
      g w * Δ (fun y => kerG (L / 2) (L / 2) ψ ((s, w), y)) x := by
    intro w hw
    have hq : ((s, w), x) ∈ C := ⟨⟨hsI, hgk hw⟩, hxK⟩
    have hfun : (fun y => F y w) = g w • fun y => kerG (L / 2) (L / 2) ψ ((s, w), y) := by
      funext y; simp only [F, poissonIntegrand, kerG, Pi.smul_apply, smul_eq_mul]; ring
    have hca : ContDiffAt ℝ 2 (fun y => kerG (L / 2) (L / 2) ψ ((s, w), y)) x :=
      ((contDiffAt_kerG hψ (hne _ hq).1 (hne _ hq).2).comp x
        (by fun_prop : ContDiff ℝ ∞ fun y : R3 => ((s, w), y)).contDiffAt).of_le (by simp)
    rw [hfun, InnerProductSpace.laplacian_smul _ hca, smul_eq_mul]
  have hbd : ‖∫ w in tsupport g, Δ (fun y => F y w) x‖ ≤
      ∫ w in tsupport g, |g w| * max M₀ 0 := by
    refine norm_integral_le_of_norm_le hgI.integrableOn
      ((ae_restrict_mem (isClosed_tsupport g).measurableSet).mono fun w hw => ?_)
    rw [hpt w hw, Real.norm_eq_abs, abs_mul]
    have hq : ((s, w), x) ∈ C := ⟨⟨hsI, hgk hw⟩, hxK⟩
    have := hM₀ _ hq
    rw [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_left (this.trans (le_max_left _ _)) (abs_nonneg _)
  have hset : ∫ w in tsupport g, |g w| * max M₀ 0 = (∫ w, |g w|) * max M₀ 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
      simp [image_eq_zero_of_notMem_tsupport hw], integral_mul_const]
  rw [smul_eq_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  rw [← Real.norm_eq_abs]
  calc (2 * Real.pi)⁻¹ * ‖∫ w in tsupport g, Δ (fun y => F y w) x‖ ≤
      (2 * Real.pi)⁻¹ * ((∫ w, |g w|) * max M₀ 0) := by
        rw [← hset]; gcongr
    _ = _ := by ring

open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D in
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D in
/-- (copy) **Step 3b.** The second interior term of `pairing_one_eq_face_sub_interior` for the
explicit lift is `≤ K ‖g‖_{L¹} ‖Δh‖_{L²(Q)}`, uniformly in the pole height `s ∈ (0, 1]`, for data
`g`
supported in a fixed compact face patch `k` off the Neumann face. -/
theorem exists_abs_interior_liftS_le_edge {L c_min C_max δ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hA : ∀ i j : Fin 3, Continuous (fun x => isoMat3 (fun _ => 1) x i j))
    (hE : IsAnisoElliptic c_min C_max (isoMat3 fun _ => 1))
    {k : Set (ℝ × ℝ)} (hk : IsCompact k) (hkc : ∀ w ∈ k, w.1 ≤ L / 2) (hδ : 0 < δ)
    {ψ : R3 → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ1 : ∀ y, ∀ w ∈ k, ‖y - facePt (L / 2) w‖ < δ → ψ y = 1) :
    ∃ K, 0 ≤ K ∧ ∀ g : ℝ × ℝ → ℝ, ∀ (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g),
      tsupport g ⊆ k → ∀ s (hs : s ∈ Set.Ioc (0 : ℝ) 1), ∀ h : R3 → ℝ, ContDiff ℝ 2 h →
        |∫ x, lapR h x * (((weakAnisoDirichletLift hL hc_min hA hE
            (embH1 L hL (liftS (L / 2) (L / 2) s g ψ)
              (((contDiff_liftS hs.1 hgc hg hψ).of_le (by simp) : ContDiff ℝ 2 _).of_le
                (by norm_num))) -
            embH1 L hL (liftS (L / 2) (L / 2) s g ψ)
              (((contDiff_liftS hs.1 hgc hg hψ).of_le (by simp) : ContDiff ℝ 2 _).of_le
                (by norm_num))).1 x : EuclideanSpace ℝ (Fin 4)) 0) ∂(μBox3 L)| ≤
          K * (∫ w, |g w|) * √(∫ x in boxSetND b3 L, lapR h x ^ 2) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_lapR_liftS_le_edge hk hkc hδ hψ hψ1
  set V := (volume (boxSetND b3 L)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨L ^ 2 / (12 * c_min) * √V * M, by positivity, fun g hg hgc hgk s hs h hh => ?_⟩
  have hv : ContDiff ℝ 2 (liftS (L / 2) (L / 2) s g ψ) :=
    (contDiff_liftS hs.1 hgc hg hψ).of_le (by simp)
  have h1 := abs_interior_le hL hc_min hA hE hv (continuous_lapR hh)
  have hi : ∀ {f : R3 → ℝ}, Continuous f → IntegrableOn f (boxSetND b3 L) := fun hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have hIg : 0 ≤ ∫ w, |g w| := integral_nonneg fun _ => abs_nonneg _
  have h2 : √(∫ x in boxSetND b3 L, lapR (liftS (L / 2) (L / 2) s g ψ) x ^ 2) ≤
      √V * (M * ∫ w, |g w|) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ M * ∫ w, |g w|), ← Real.sqrt_mul hV]
    refine Real.sqrt_le_sqrt ?_
    have hfin : volume (boxSetND b3 L) ≠ ⊤ :=
      (measure_mono (boxSetND_subset_closedBox3 L)).trans_lt
        (isCompact_closedBox3 L).measure_lt_top |>.ne
    calc ∫ x in boxSetND b3 L, lapR (liftS (L / 2) (L / 2) s g ψ) x ^ 2 ≤
        ∫ x in boxSetND b3 L, (M * ∫ w, |g w|) ^ 2 := by
          refine setIntegral_mono_on (hi ((continuous_lapR hv).pow 2))
            (integrableOn_const hfin) (measurableSet_boxSetND b3 L) fun x hx => ?_
          have := hM g hg hgc hgk s hs x hx
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = V * (M * ∫ w, |g w|) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul]; rfl
  calc _ ≤ L ^ 2 / (12 * c_min) * √(∫ x in boxSetND b3 L, lapR h x ^ 2) *
        √(∫ x in boxSetND b3 L, lapR (liftS (L / 2) (L / 2) s g ψ) x ^ 2) := h1
    _ ≤ L ^ 2 / (12 * c_min) * √(∫ x in boxSetND b3 L, lapR h x ^ 2) * (√V * (M * ∫ w, |g w|)) := by
        gcongr
    _ = _ := by ring


/-- The swapped-face version of `exists_abs_lapR_liftS_le_edge`. -/
theorem exists_abs_lapR_liftS_swap_le_edge {L δ : ℝ} {k : Set (ℝ × ℝ)} (hk : IsCompact k)
    (hkc : ∀ w ∈ k, w.1 ≤ L / 2) (hδ : 0 < δ) {ψ : R3 → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ1 : ∀ y, ∀ w ∈ k, ‖y - facePt (L / 2) w‖ < δ → ψ y = 1) :
    ∃ M, 0 ≤ M ∧ ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ k → ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ boxSetND b3 L,
        |lapR (liftS (L / 2) (L / 2) s g ψ ∘ swap01) x| ≤ M * ∫ w, |g w| := by
  obtain ⟨M, hM, H⟩ := exists_abs_lapR_liftS_le_edge hk hkc hδ hψ hψ1
  refine ⟨M, hM, fun g hg hgc hgk s hs x hx => ?_⟩
  rw [lapR_comp_swap01]
  exact H g hg hgc hgk s hs _ (swap01_mem_boxSetND hx)

end Edge

/-! ## The Laplace pairing of two edge data: the kernel formula -/

section Laplace

variable {L z ρ : ℝ}

/-- The Laplace DtN pairing. -/
abbrev D1 (hL : 0 < L) (u v : H1Box3 L) : ℝ :=
  weakAnisoDtNPairing hL one_pos (continuous_isoMat3 continuous_const)
    (isAnisoElliptic_isoMat3 one_bounds) u v

theorem abs_sub_le_of_tendsto {X F B : ℝ} {f a : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 F))
    (ha : Tendsto a (𝓝[>] 0) (𝓝 0)) (h : ∀ t ∈ Ioc (0 : ℝ) 1, |X - f t| ≤ a t + B) :
    |X - F| ≤ B := by
  have h1 : Tendsto (fun t => |X - f t| - a t) (𝓝[>] 0) (𝓝 (|X - F| - 0)) :=
    ((tendsto_const_nhds.sub hf).abs).sub ha
  rw [sub_zero] at h1
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  linarith [h t ⟨ht.1, ht.2.le⟩]

/-- `D₁` is invariant under the swap `x₀ ↔ x₁`. -/
theorem D1_swap (hL : 0 < L) {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    D1 hL (embH1 L hL (f ∘ swap01) (contDiff_comp_faceIso 1 true hf))
        (embH1 L hL (g ∘ swap01) (contDiff_comp_faceIso 1 true hg)) =
      D1 hL (embH1 L hL f hf) (embH1 L hL g hg) := by
  have := weakAnisoDtNPairing_pullback hL one_pos 1 true (γ := fun _ => (1 : ℝ))
    continuous_const one_bounds (embH1 L hL f hf) (embH1 L hL g hg)
  rw [pullbackH1Face_embH1, pullbackH1Face_embH1] at this
  exact this

theorem boxPoint_eq_xN (L : ℝ) (y : Fin 2 → ℝ) :
    boxPoint b3 0 (L / 2) y = xN L (y 0, y 1) := by
  ext i
  fin_cases i
  · simp [boxPoint_coord]
  · simp [boxPoint_coord]
  · simp [boxPoint_coord]; rfl

theorem bump_eq_zero_of_norm {b : ContDiffBump (edgePt L z)} {x : R3}
    (hx : b.rOut ≤ ‖x - edgePt L z‖) : b x = 0 :=
  b.zero_of_le_dist (by rw [dist_eq_norm]; exact hx)

theorem boxCube_subset_Icc (L : ℝ) :
    boxCube 2 L ⊆ Icc (fun _ : Fin 2 => -L / 2) (fun _ => L / 2) := fun _ hy =>
  ⟨fun i => (hy i (mem_univ _)).1.le, fun i => (hy i (mem_univ _)).2⟩

theorem integrableOn_boxCube {f : (Fin 2 → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxCube 2 L) :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set (boxCube_subset_Icc L)

theorem bump_abs_le_one (b : ContDiffBump (edgePt L z)) (y : R3) : |b y| ≤ 1 := by
  rw [abs_of_nonneg b.nonneg]; exact b.le_one

/-- **The Laplace edge formula (step A, core).** For data `g`, `h` on the patch (off the edge),
the Laplace pairing of the edge datum `ψ_B (g − g∘ρ)` on `{x₁ = L/2}` with the swapped edge datum
`ψ_S (h − h∘ρ) ∘ swap` on `{x₀ = L/2}` is the edge-kernel double integral, up to
`K ‖g‖_{L¹} ‖h‖_{L¹}` with `K` uniform in the data (also up to the edge). -/
theorem exists_laplace_edge_formula (hL : 0 < L) (hρ : 0 < ρ) (hρz : 9 * ρ ≤ L / 2 - |z|) :
    ∃ K, 0 ≤ K ∧ ∀ g h : ℝ × ℝ → ℝ, ∀ (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hh : ContDiff ℝ (⊤ : ℕ∞) h),
      HasCompactSupport g → HasCompactSupport h → tsupport g ⊆ patch L z ρ →
      tsupport h ⊆ patch L z ρ → (∀ w ∈ tsupport g, w.1 < L / 2) →
      (∀ w ∈ tsupport h, w.1 < L / 2) →
      |D1 hL (embH1 L hL (edgeDatum (L / 2) g (bumpB L z ρ hρ))
            ((contDiff_edgeDatum hg (bumpB L z ρ hρ).contDiff).of_le (by simp)))
          (embH1 L hL (edgeDatum (L / 2) h (bumpS L z ρ hρ) ∘ swap01)
            (contDiff_comp_faceIso 1 true
              ((contDiff_edgeDatum hh (bumpS L z ρ hρ).contDiff).of_le (by simp)))) -
        ∫ y in boxCube 2 L, h (y 0, y 1) *
          (∫ w, g w * kerN (L / 2) (L / 2) 0 (boxPoint b3 0 (L / 2) y) w) / (2 * Real.pi)| ≤
        K * (∫ w, |g w|) * ∫ w, |h w| := by
  have hA : ∀ i j : Fin 3, Continuous (fun x => isoMat3 (fun _ => (1 : ℝ)) x i j) :=
    continuous_isoMat3 continuous_const
  have hE : IsAnisoElliptic 1 1 (isoMat3 fun _ => (1 : ℝ)) := isAnisoElliptic_isoMat3 one_bounds
  set bB := bumpB L z ρ hρ
  set bS := bumpS L z ρ hρ
  set ψB : R3 → ℝ := ⇑bB
  set ψS : R3 → ℝ := ⇑bS
  have hψB : ContDiff ℝ (⊤ : ℕ∞) ψB := bB.contDiff
  have hψS : ContDiff ℝ (⊤ : ℕ∞) ψS := bS.contDiff
  have hBin : bB.rIn = 8 * ρ := rfl
  have hBout : bB.rOut = 9 * ρ := rfl
  have hSin : bS.rIn = 6 * ρ := rfl
  have hSout : bS.rOut = 7 * ρ := rfl
  have hψBbd := bump_bd hρz (b := bB) (by rw [hBout])
  have hψSbd := bump_bd hρz (b := bS) (by rw [hSout]; linarith)
  have hψB1 := bump_one_near hρ (b := bB) (by rw [hBin]; linarith)
  have hψS1 := bump_one_near hρ (b := bS) (by rw [hSin]; linarith)
  have hkc : ∀ w ∈ patch L z ρ, w.1 ≤ L / 2 := fun w hw => patch_fst_le hw
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_abs_interior_liftS_le_edge hL one_pos hA hE
    (isCompact_patch L z ρ) hkc hρ hψB hψB1
  obtain ⟨M, hM0, hM⟩ := exists_abs_lapR_liftS_swap_le_edge (isCompact_patch L z ρ) hkc hρ hψS
    hψS1
  set V := (volume (boxSetND b3 L)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨K₁ * (√V * M), by positivity, fun g h hg hh hgc hhc hgk hhk hgs hhs => ?_⟩
  set bp : (Fin 2 → ℝ) → R3 := fun y => boxPoint b3 0 (L / 2) y with hbp_def
  have hbp : Continuous bp := continuous_boxPoint b3 0 (L / 2)
  have hbp0 : ∀ y, bp y 0 = L / 2 := fun y => by simp [bp, boxPoint_coord]
  have hIg : 0 ≤ ∫ w, |g w| := integral_nonneg fun _ => abs_nonneg _
  have hIh : 0 ≤ ∫ w, |h w| := integral_nonneg fun _ => abs_nonneg _
  have h2 : 0 < L / 2 := half_pos hL
  have hz := abs_nonneg z
  have hz1 := le_abs_self z
  have hz2 := neg_abs_le z
  -- the swapped lift of `h`
  set H : ℝ → R3 → ℝ := fun s' => liftS (L / 2) (L / 2) s' h ψS ∘ swap01 with hH_def
  have hH2 : ∀ s' (hs' : 0 < s'), ContDiff ℝ 2 (H s') := fun s' hs' =>
    contDiff_comp_faceIso 1 true ((contDiff_liftS hs' hhc hh hψS).of_le (by simp))
  have hHzero : ∀ s' x, ψS (swap01 x) = 0 → H s' x = 0 := fun s' x hx => by
    simp [hH_def, liftS, hx]
  have hHfar : ∀ s' (x : R3) (i : Fin 3), 7 * ρ ≤ |x i - edgePt L z i| → H s' x = 0 := by
    intro s' x i hi
    refine hHzero s' x (bump_eq_zero_of_norm ?_)
    rw [norm_swap01_sub_edgePt, hSout]
    exact hi.trans (by simpa using abs_coord_le_norm (x - edgePt L z) i)
  -- step (iii): the face/interior split for the two explicit lifts
  have hsplit : ∀ s (hs : s ∈ Ioc (0 : ℝ) 1), ∀ s' (hs' : s' ∈ Ioc (0 : ℝ) 1),
      |D1 hL (embH1 L hL (liftS (L / 2) (L / 2) s g ψB)
            ((contDiff_liftS hs.1 hgc hg hψB).of_le (by simp)))
          (embH1 L hL (H s') ((hH2 s' hs'.1).of_le (by norm_num))) -
        ∫ y in boxCube 2 L, H s' (bp y) * gradVec (liftS (L / 2) (L / 2) s g ψB) (bp y) 0| ≤
        K₁ * (√V * M) * (∫ w, |g w|) * ∫ w, |h w| := by
    intro s hs s' hs'
    have hv2 : ContDiff ℝ 2 (liftS (L / 2) (L / 2) s g ψB) :=
      (contDiff_liftS hs.1 hgc hg hψB).of_le (by simp)
    have hhb : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        (j ≠ 0 → H s' (boxPoint b3 j (L / 2) y) = 0) ∧ H s' (boxPoint b3 j (-L / 2) y) = 0 := by
      intro j y _
      refine ⟨fun hj => ?_, ?_⟩
      · fin_cases j
        · exact absurd rfl hj
        · simp only [hH_def, Function.comp_apply, liftS]
          rw [edgePoisson_of_eq (by simp [swap01_apply, boxPoint_coord])]
          simp
        · refine hHfar s' _ 2 ?_
          simp only [boxPoint_coord, edgePt_two]
          simp only [Nat.reduceAdd, Fin.reduceFinMk, Fin.isValue, Fin.insertNth_apply_same]
          rw [abs_of_nonneg (by linarith)]; linarith
      · refine hHfar s' _ j ?_
        fin_cases j <;> simp only [boxPoint_coord, Fin.insertNth_apply_same, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Fin.isValue, edgePt_zero, edgePt_one, edgePt_two]
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
    have e := pairing_one_eq_face_sub_interior hL one_pos hA hE hv2 (hH2 s' hs'.1) hhb
    have h0 : ∫ x in boxSetND b3 L, H s' x * lapR (liftS (L / 2) (L / 2) s g ψB) x = 0 := by
      refine integral_mul_lapR_liftS_eq_zero hs.1 hgc hg hψB fun x _ hx => ?_
      have hne : ψS (swap01 x) ≠ 0 := fun h0 => hx (hHzero s' x h0)
      have hlt := norm_lt_of_bump_ne (b := bS) hne
      rw [norm_swap01_sub_edgePt, hSout] at hlt
      exact bump_eventuallyEq_one (b := bB) (by rw [hBin]; linarith)
    have hI := hK₁ g hg hgc hgk s hs (H s') (hH2 s' hs'.1)
    have hsq : √(∫ x in boxSetND b3 L, lapR (H s') x ^ 2) ≤ √V * (M * ∫ w, |h w|) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ M * ∫ w, |h w|), ← Real.sqrt_mul hV]
      refine Real.sqrt_le_sqrt ?_
      have hfin : volume (boxSetND b3 L) ≠ ⊤ :=
        (measure_mono (boxSetND_subset_closedBox3 L)).trans_lt
          (isCompact_closedBox3 L).measure_lt_top |>.ne
      have hci : IntegrableOn (fun x => lapR (H s') x ^ 2) (boxSetND b3 L) :=
        (((continuous_lapR (hH2 s' hs'.1)).pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
      calc ∫ x in boxSetND b3 L, lapR (H s') x ^ 2 ≤
          ∫ x in boxSetND b3 L, (M * ∫ w, |h w|) ^ 2 := by
            refine setIntegral_mono_on hci (integrableOn_const hfin)
              (measurableSet_boxSetND b3 L) fun x hx => ?_
            have := hM h hh hhc hhk s' hs' x hx
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = V * (M * ∫ w, |h w|) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul]; rfl
    have hI' : |∫ x, lapR (H s') x * (((weakAnisoDirichletLift hL one_pos hA hE
          (embH1 L hL (liftS (L / 2) (L / 2) s g ψB) (hv2.of_le (by norm_num))) -
          embH1 L hL (liftS (L / 2) (L / 2) s g ψB) (hv2.of_le (by norm_num))).1 x :
            EuclideanSpace ℝ (Fin 4)) 0) ∂(μBox3 L)| ≤
        K₁ * (√V * M) * (∫ w, |g w|) * ∫ w, |h w| := by
      refine hI.trans ?_
      calc K₁ * (∫ w, |g w|) * √(∫ x in boxSetND b3 L, lapR (H s') x ^ 2) ≤
          K₁ * (∫ w, |g w|) * (√V * (M * ∫ w, |h w|)) := by gcongr
        _ = _ := by ring
    have e' : D1 hL (embH1 L hL (liftS (L / 2) (L / 2) s g ψB)
            ((contDiff_liftS hs.1 hgc hg hψB).of_le (by simp)))
          (embH1 L hL (H s') ((hH2 s' hs'.1).of_le (by norm_num))) -
        ∫ y in boxCube 2 L, H s' (bp y) * gradVec (liftS (L / 2) (L / 2) s g ψB) (bp y) 0 =
        -∫ x, lapR (H s') x * (((weakAnisoDirichletLift hL one_pos hA hE
          (embH1 L hL (liftS (L / 2) (L / 2) s g ψB) (hv2.of_le (by norm_num))) -
          embH1 L hL (liftS (L / 2) (L / 2) s g ψB) (hv2.of_le (by norm_num))).1 x :
            EuclideanSpace ℝ (Fin 4)) 0) ∂(μBox3 L) := by
      have e2 : D1 hL (embH1 L hL (liftS (L / 2) (L / 2) s g ψB)
            ((contDiff_liftS hs.1 hgc hg hψB).of_le (by simp)))
          (embH1 L hL (H s') ((hH2 s' hs'.1).of_le (by norm_num))) = _ := e
      rw [e2, h0]
      ring
    rw [e', abs_neg]
    exact hI'
  -- the two edge data and the swapped input datum
  have hEg1 : ContDiff ℝ 1 (edgeDatum (L / 2) g ψB) := (contDiff_edgeDatum hg hψB).of_le (by simp)
  have hEh1 : ContDiff ℝ 1 (edgeDatum (L / 2) h ψS) := (contDiff_edgeDatum hh hψS).of_le (by simp)
  set E := embH1 L hL (edgeDatum (L / 2) g ψB) hEg1
  set E' := embH1 L hL (edgeDatum (L / 2) h ψS ∘ swap01) (contDiff_comp_faceIso 1 true hEh1)
  set Ew := embH1 L hL (edgeDatum (L / 2) g ψB ∘ swap01) (contDiff_comp_faceIso 1 true hEg1)
  have hEgg : edgeDatum (L / 2) g ψB = (edgeDatum (L / 2) g ψB ∘ swap01) ∘ swap01 := by
    funext x; simp [swap01_swap01]
  -- step (ii): the second slot, through the swap
  obtain ⟨η', hη', hη'b⟩ := exists_abs_pairing_edgeDatum_sub_liftS_le hL one_pos hA hE hhc hh
    bS.hasCompactSupport hψS hψSbd Ew
  have hslot2 : ∀ s' (hs' : 0 < s'), |D1 hL E E' -
      D1 hL E (embH1 L hL (H s') ((hH2 s' hs').of_le (by norm_num)))| ≤ η' s' := by
    intro s' hs'
    have hl1 : ContDiff ℝ 1 (liftS (L / 2) (L / 2) s' h ψS) :=
      (contDiff_liftS hs' hhc hh hψS).of_le (by simp)
    have a1 : D1 hL E E' = D1 hL (embH1 L hL (edgeDatum (L / 2) h ψS) hEh1) Ew := by
      rw [D1, weakAnisoDtNPairing_symm]
      have := D1_swap hL hEh1 (contDiff_comp_faceIso 1 true hEg1)
      rw [← this]
      exact congrArg _ (embH1_congr hL hEgg _ _)
    have a2 : D1 hL E (embH1 L hL (H s') ((hH2 s' hs').of_le (by norm_num))) =
        D1 hL (embH1 L hL (liftS (L / 2) (L / 2) s' h ψS) hl1) Ew := by
      rw [D1, weakAnisoDtNPairing_symm]
      have := D1_swap hL hl1 (contDiff_comp_faceIso 1 true hEg1)
      rw [← this]
      exact congrArg _ (embH1_congr hL hEgg _ _)
    rw [a1, a2]
    exact hη'b s' hs'
  -- the inner kernel integral, continuous on the face
  set G0 : (Fin 2 → ℝ) → ℝ := fun y => ∫ w, g w * kerN (L / 2) (L / 2) 0 (bp y) w
  have hG0 : Continuous G0 := by
    have hf := continuous_kerN_integrand (c := L / 2) (b := L / 2) hg.continuous hgs
      (X := Fin 2 → ℝ) (xf := bp) hbp hbp0 (sf := fun _ => (0 : ℝ)) continuous_const
    have hc := continuous_parametric_integral_of_continuous (μ := (volume : Measure (ℝ × ℝ)))
      (f := fun (y : Fin 2 → ℝ) (w : ℝ × ℝ) =>
      g w * kerN (L / 2) (L / 2) 0 (bp y) w) hf hgc
    refine hc.congr fun y => ?_
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
      rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
  set Phi : (Fin 2 → ℝ) → ℝ := fun y => ψB (bp y) * G0 y / (2 * Real.pi)
  have hPhi : Continuous Phi := ((hψB.continuous.comp hbp).mul hG0).div_const _
  set Face0 : ℝ → ℝ := fun s' => ∫ y in boxCube 2 L, H s' (bp y) * Phi y
  set Target := ∫ y in boxCube 2 L, h (y 0, y 1) * G0 y / (2 * Real.pi)
  -- step (iv): for each `s'`, let `s → 0`
  have hstep4 : ∀ s' ∈ Ioc (0 : ℝ) 1, |D1 hL E E' - Face0 s'| ≤
      η' s' + K₁ * (√V * M) * (∫ w, |g w|) * ∫ w, |h w| := by
    intro s' hs'
    obtain ⟨η, hη, hηb⟩ := exists_abs_pairing_edgeDatum_sub_liftS_le hL one_pos hA hE hgc hg
      bB.hasCompactSupport hψB hψBbd (embH1 L hL (H s') ((hH2 s' hs'.1).of_le (by norm_num)))
    have hlim := tendsto_faceTerm_liftS (L := L) hgc hg hψB hgs (hH2 s' hs'.1).continuous
    refine abs_sub_le_of_tendsto hlim hη fun s hs => ?_
    have t1 := hslot2 s' hs'.1
    have t2 := hηb s hs.1
    have t3 := hsplit s hs s' hs'
    have : |D1 hL E E' - ∫ y in boxCube 2 L, H s' (boxPoint b3 0 (L / 2) y) *
        gradVec (liftS (L / 2) (L / 2) s g ψB) (boxPoint b3 0 (L / 2) y) 0| ≤
        η' s' + η s + K₁ * (√V * M) * (∫ w, |g w|) * ∫ w, |h w| := by
      calc _ ≤ |D1 hL E E' - D1 hL E (embH1 L hL (H s') ((hH2 s' hs'.1).of_le (by norm_num)))| +
            |D1 hL E (embH1 L hL (H s') ((hH2 s' hs'.1).of_le (by norm_num))) -
              D1 hL (embH1 L hL (liftS (L / 2) (L / 2) s g ψB)
                ((contDiff_liftS hs.1 hgc hg hψB).of_le (by simp)))
                (embH1 L hL (H s') ((hH2 s' hs'.1).of_le (by norm_num)))| +
            |D1 hL (embH1 L hL (liftS (L / 2) (L / 2) s g ψB)
                ((contDiff_liftS hs.1 hgc hg hψB).of_le (by simp)))
                (embH1 L hL (H s') ((hH2 s' hs'.1).of_le (by norm_num))) -
              ∫ y in boxCube 2 L, H s' (bp y) * gradVec (liftS (L / 2) (L / 2) s g ψB) (bp y) 0| :=
            by
              exact (abs_sub_le _ _ _).trans (add_le_add (abs_sub_le _ _ _) le_rfl)
        _ ≤ _ := by linarith
    linarith
  -- step (v): let `s' → 0`
  obtain ⟨ε₀, hε₀, hε₀b⟩ := exists_faceErr_bound hhc (hh.of_le (by simp)) (L / 2)
  have hface : ∀ y ∈ boxCube 2 L,
      edgeDatum (L / 2) h ψS (swap01 (bp y)) * Phi y = h (y 0, y 1) * G0 y / (2 * Real.pi) := by
    intro y hy
    have hy0 : y 0 ≤ L / 2 := (hy 0 (mem_univ _)).2
    have hpr : facePrL (swap01 (bp y)) = (y 0, y 1) := by
      rw [show bp y = xN L (y 0, y 1) from boxPoint_eq_xN L y, xN, swap01_swap01]
      simp [facePrL_apply]
    have hrefl : h (faceReflect (L / 2) (y 0, y 1)) = 0 := by
      by_contra hne
      have := hhs _ (subset_tsupport _ hne)
      simp only [faceReflect] at this
      linarith
    simp only [edgeDatum, hpr, hrefl, sub_zero, Phi]
    by_cases hh0 : h (y 0, y 1) = 0
    · simp [hh0]
    have hk : (y 0, y 1) ∈ patch L z ρ := hhk (subset_tsupport _ hh0)
    have hn : ‖bp y - edgePt L z‖ ≤ 4 * ρ := by
      rw [show bp y = swap01 (facePt (L / 2) (y 0, y 1)) from boxPoint_eq_xN L y,
        norm_swap01_sub_edgePt]
      exact norm_facePt_sub_edgePt_le hρ hk
    have e1 : ψB (bp y) = 1 := bump_eq_one (b := bB) (by rw [hBin]; linarith)
    have e2 : ψS (swap01 (bp y)) = 1 :=
      bump_eq_one (b := bS) (by rw [norm_swap01_sub_edgePt, hSin]; linarith)
    rw [e1, e2]
    ring
  have hTarget : Target = ∫ y in boxCube 2 L, edgeDatum (L / 2) h ψS (swap01 (bp y)) * Phi y :=
    (setIntegral_congr_fun (measurableSet_boxCube 2 L) hface).symm
  have hcE : Continuous fun y => edgeDatum (L / 2) h ψS (swap01 (bp y)) :=
    (contDiff_edgeDatum hh hψS).continuous.comp ((swap01 : R3 ≃ₗᵢ[ℝ] R3).continuous.comp hbp)
  have hface0 : ∀ s' (hs' : 0 < s'), |Face0 s' - Target| ≤ ε₀ s' * ∫ y in boxCube 2 L, |Phi y| := by
    intro s' hs'
    have hcH : Continuous fun y => H s' (bp y) := (hH2 s' hs').continuous.comp hbp
    have hsub : Face0 s' - ∫ y in boxCube 2 L, edgeDatum (L / 2) h ψS (swap01 (bp y)) * Phi y =
        ∫ y in boxCube 2 L, (H s' (bp y) * Phi y -
          edgeDatum (L / 2) h ψS (swap01 (bp y)) * Phi y) :=
      (integral_sub (integrableOn_boxCube (hcH.mul hPhi))
        (integrableOn_boxCube (hcE.mul hPhi))).symm
    rw [hTarget, hsub]
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_boxCube ((hcH.mul hPhi).sub (hcE.mul hPhi)).abs)
      (integrableOn_boxCube (continuous_const.mul hPhi.abs)) (measurableSet_boxCube 2 L)
      fun y _ => ?_
    have hx1 : (swap01 (bp y)) 1 = L / 2 := by simp [bp, swap01_apply, boxPoint_coord]
    have hd := liftS_sub_errS_of_face (c := L / 2) (ψ := ψS) hs' hhc hh.continuous hx1
    have hb := abs_errS_le (c := L / 2) (g := h) (ψ := ψS) hs' hx1.le
      (bump_abs_le_one bS) (hε₀b s' hs')
    have : H s' (bp y) - edgeDatum (L / 2) h ψS (swap01 (bp y)) =
        errS (L / 2) (L / 2) s' h ψS (swap01 (bp y)) := by
      simp only [hH_def, Function.comp_apply]; linarith
    rw [← sub_mul, this, abs_mul]
    have := abs_nonneg (Phi y)
    nlinarith
  have hlim5 : Tendsto Face0 (𝓝[>] 0) (𝓝 Target) := by
    have hb : Tendsto (fun s' => ε₀ s' * ∫ y in boxCube 2 L, |Phi y|) (𝓝[>] 0) (𝓝 0) := by
      simpa using hε₀.mul_const (∫ y in boxCube 2 L, |Phi y|)
    have : Tendsto (fun s' => Face0 s' - Target) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [self_mem_nhdsWithin] with s' hs'
      rw [Real.norm_eq_abs]
      exact hface0 s' hs'
    simpa using this.add_const Target
  have final := abs_sub_le_of_tendsto hlim5 hη' hstep4
  calc _ ≤ K₁ * (√V * M) * (∫ w, |g w|) * ∫ w, |h w| := final
    _ = _ := by ring

end Laplace

/-! ## Product tests and their traces -/

section Tests

variable {L z ρ : ℝ}

/-- The normal profile: `0` up to `t₀ = (R₀ + L/2)/2`, `1` at `L/2`. -/
def chiN (L R₀ : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (R₀ + L / 2) / 2) / (L / 2 - (R₀ + L / 2) / 2))

theorem contDiff_chiN (L R₀ : ℝ) : ContDiff ℝ ∞ (chiN L R₀) := by
  unfold chiN
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem chiN_zero {R₀ : ℝ} (hR : R₀ < L / 2) {t : ℝ} (ht : t ≤ (R₀ + L / 2) / 2) :
    chiN L R₀ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem chiN_half {R₀ : ℝ} (hR : R₀ < L / 2) : chiN L R₀ (L / 2) = 1 := by
  unfold chiN
  rw [div_self (by linarith)]
  exact Real.smoothTransition.one_of_one_le le_rfl

/-- The two coordinate windows of the patch. -/
def win1 (L ρ : ℝ) : Set ℝ := Ioo (L / 2 - 2 * ρ) (L / 2)
def win2 (z ρ : ℝ) : Set ℝ := Ioo (z - 2 * ρ) (z + 2 * ρ)

/-- A test on the patch: smooth, supported in the windows. -/
structure IsPatchTest (L z ρ : ℝ) (η₁ η₂ : ℝ → ℝ) : Prop where
  smooth₁ : ContDiff ℝ ∞ η₁
  smooth₂ : ContDiff ℝ ∞ η₂
  supp₁ : tsupport η₁ ⊆ win1 L ρ
  supp₂ : tsupport η₂ ⊆ win2 z ρ

theorem eq_zero_of_notMem_win {η : ℝ → ℝ} {I : Set ℝ} (h : tsupport η ⊆ I) {t : ℝ} (ht : t ∉ I) :
    η t = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => ht (h h')

/-- `f(w) η₁(w.1) η₂(w.2)`. -/
def prodFn (f : ℝ × ℝ → ℝ) (η₁ η₂ : ℝ → ℝ) (w : ℝ × ℝ) : ℝ := f w * (η₁ w.1 * η₂ w.2)

theorem tsupport_prodFn_subset (f : ℝ × ℝ → ℝ) (η₁ η₂ : ℝ → ℝ) :
    tsupport (prodFn f η₁ η₂) ⊆ tsupport η₁ ×ˢ tsupport η₂ := by
  refine closure_minimal (fun w hw => ?_) ((isClosed_tsupport _).prod (isClosed_tsupport _))
  have hw' : prodFn f η₁ η₂ w ≠ 0 := hw
  simp only [prodFn, ne_eq, mul_eq_zero, not_or] at hw'
  exact ⟨subset_tsupport _ hw'.2.1, subset_tsupport _ hw'.2.2⟩

theorem IsPatchTest.tsupport_subset {η₁ η₂ : ℝ → ℝ} (h : IsPatchTest L z ρ η₁ η₂)
    (f : ℝ × ℝ → ℝ) : tsupport (prodFn f η₁ η₂) ⊆ patch L z ρ := fun w hw => by
  obtain ⟨h1, h2⟩ := tsupport_prodFn_subset f η₁ η₂ hw
  have a := h.supp₁ h1
  have b := h.supp₂ h2
  exact ⟨⟨a.1.le, a.2.le⟩, b.1.le, b.2.le⟩

theorem IsPatchTest.lt {η₁ η₂ : ℝ → ℝ} (h : IsPatchTest L z ρ η₁ η₂) (f : ℝ × ℝ → ℝ) :
    ∀ w ∈ tsupport (prodFn f η₁ η₂), w.1 < L / 2 := fun _ hw =>
  (h.supp₁ (tsupport_prodFn_subset f η₁ η₂ hw).1).2

theorem IsPatchTest.hasCompactSupport {η₁ η₂ : ℝ → ℝ} (h : IsPatchTest L z ρ η₁ η₂)
    (f : ℝ × ℝ → ℝ) : HasCompactSupport (prodFn f η₁ η₂) :=
  (isCompact_patch L z ρ).of_isClosed_subset (isClosed_tsupport _) (h.tsupport_subset f)

theorem IsPatchTest.contDiff {η₁ η₂ : ℝ → ℝ} (h : IsPatchTest L z ρ η₁ η₂) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (prodFn f η₁ η₂) := by
  unfold prodFn
  exact hf.mul ((h.smooth₁.comp contDiff_fst).mul (h.smooth₂.comp contDiff_snd))

theorem IsPatchTest.hasCompactSupport₁ {η₁ η₂ : ℝ → ℝ} (h : IsPatchTest L z ρ η₁ η₂) :
    HasCompactSupport η₁ :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (h.supp₁.trans Ioo_subset_Icc_self)

theorem IsPatchTest.hasCompactSupport₂ {η₁ η₂ : ℝ → ℝ} (h : IsPatchTest L z ρ η₁ η₂) :
    HasCompactSupport η₂ :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (h.supp₂.trans Ioo_subset_Icc_self)

theorem integral_abs_mul_prod (η₁ η₂ : ℝ → ℝ) :
    ∫ w : ℝ × ℝ, |η₁ w.1 * η₂ w.2| = (∫ t, |η₁ t|) * ∫ t, |η₂ t| := by
  simp_rw [abs_mul]
  rw [Measure.volume_eq_prod]
  exact integral_prod_mul (fun t => |η₁ t|) (fun t => |η₂ t|)

theorem IsPatchTest.integrable_prod {η₁ η₂ : ℝ → ℝ} (h : IsPatchTest L z ρ η₁ η₂) :
    Integrable fun w : ℝ × ℝ => |η₁ w.1 * η₂ w.2| := by
  simp_rw [abs_mul]
  rw [Measure.volume_eq_prod]
  exact ((h.smooth₁.continuous.integrable_of_hasCompactSupport h.hasCompactSupport₁).abs).mul_prod
    ((h.smooth₂.continuous.integrable_of_hasCompactSupport h.hasCompactSupport₂).abs)

/-- `‖f η₁ ⊗ η₂‖_{L¹} ≤ B ‖η₁‖₁ ‖η₂‖₁` when `|f| ≤ B`. -/
theorem IsPatchTest.integral_abs_prodFn_le {η₁ η₂ : ℝ → ℝ} (h : IsPatchTest L z ρ η₁ η₂)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {B : ℝ} (hB : ∀ w, |f w| ≤ B) :
    ∫ w, |prodFn f η₁ η₂ w| ≤ B * ((∫ t, |η₁ t|) * ∫ t, |η₂ t|) := by
  rw [← integral_abs_mul_prod, ← integral_const_mul]
  refine integral_mono ((h.contDiff hf).continuous.integrable_of_hasCompactSupport
    (h.hasCompactSupport f)).abs (h.integrable_prod.const_mul B) fun w => ?_
  simp only [prodFn, abs_mul]
  rw [← abs_mul]
  exact mul_le_mul_of_nonneg_right (hB w) (abs_nonneg _)

theorem IsPatchTest.faceL1_le {η₁ η₂ : ℝ → ℝ} (h : IsPatchTest L z ρ η₁ η₂) :
    faceL1 L η₁ η₂ ≤ (∫ t, |η₁ t|) * ∫ t, |η₂ t| := by
  rw [← integral_abs_mul_prod]
  exact setIntegral_le_integral h.integrable_prod (Eventually.of_forall fun _ => abs_nonneg _)

theorem sepTest_comp_faceIso1_symm (χ η₁ η₂ : ℝ → ℝ) (x : R3) :
    (sepTest χ η₁ η₂ ∘ (faceIso 1 true).symm) x = χ (x 1) * η₁ (x 0) * η₂ (x 2) := by
  simp only [Function.comp_apply, sepTest, faceIso_symm_apply]
  simp [Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide)
    (show (2 : Fin 3) ≠ 1 by decide)]

theorem sepTest_comp_faceIso0_symm (χ η₁ η₂ : ℝ → ℝ) (x : R3) :
    (sepTest χ η₁ η₂ ∘ (faceIso 0 true).symm) x = χ (x 0) * η₁ (x 1) * η₂ (x 2) := by
  simp only [Function.comp_apply, sepTest, faceIso_symm_apply]
  simp

/-- The input datum on the face `{x₁ = L/2}`: `σ₀(w₀, L/2, w₂) η₁(w₀) η₂(w₂)`. -/
abbrev gIn (L : ℝ) (σ₀ : R3 → ℝ) (η₁ η₂ : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  prodFn (fun w => σ₀ (facePt (L / 2) w)) η₁ η₂

/-- The output datum on the face `{x₀ = L/2}`: `σ₀(L/2, u₁, u₂) θ₁(u₁) θ₂(u₂)`. -/
abbrev hOut (L : ℝ) (σ₀ : R3 → ℝ) (θ₁ θ₂ : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  prodFn (fun u => σ₀ (xN L u)) θ₁ θ₂

theorem bdry_coords {x : R3} (hx : IsBoxBdryPoint L x) {i j : Fin 3}
    (hij : i ≠ j) (hi : |x i| < L / 2) (hj : |x j| < L / 2) (k : Fin 3) (hki : k ≠ i)
    (hkj : k ≠ j) : |x k| = L / 2 := by
  obtain ⟨_, m, hm⟩ := hx
  have : m = k := by
    by_contra hmk
    fin_cases m <;> fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all
  exact this ▸ hm

/-- **The input trace.** On the boundary, `σ₀ · (χ(x₁) η₁(x₀) η₂(x₂))` is the edge datum of
`gIn` with the big cut-off. -/
theorem trace_in (hL : 0 < L) (hρ : 0 < ρ) (hρz : 9 * ρ ≤ L / 2 - |z|) {R₀ : ℝ}
    (hR₀ : -L / 2 ≤ R₀) (hR : R₀ < L / 2) (σ₀ : R3 → ℝ) {η₁ η₂ : ℝ → ℝ}
    (h : IsPatchTest L z ρ η₁ η₂) (x : R3) (hx : IsBoxBdryPoint L x) :
    σ₀ x * (sepTest (chiN L R₀) η₁ η₂ ∘ (faceIso 1 true).symm) x =
      edgeDatum (L / 2) (gIn L σ₀ η₁ η₂) (bumpB L z ρ hρ) x := by
  rw [sepTest_comp_faceIso1_symm]
  have hz := abs_nonneg z
  have hz1 := le_abs_self z
  have hz2 := neg_abs_le z
  have hx0 := abs_le.1 (hx.1 0)
  have hx1 := abs_le.1 (hx.1 1)
  have hr : gIn L σ₀ η₁ η₂ (faceReflect (L / 2) (facePrL x)) = 0 := by
    simp only [prodFn, faceReflect, facePrL_apply]
    rw [eq_zero_of_notMem_win h.supp₁ (fun hm => by simp only [win1, mem_Ioo] at hm; linarith)]
    ring
  simp only [edgeDatum]
  rw [hr, sub_zero]
  simp only [prodFn, facePrL_apply]
  by_cases hη : η₁ (x 0) * η₂ (x 2) = 0
  · rw [hη]
    have : η₁ (x 0) = 0 ∨ η₂ (x 2) = 0 := mul_eq_zero.1 hη
    rcases this with h0 | h0 <;> simp [h0]
  obtain ⟨h0, h2⟩ := mul_ne_zero_iff.1 hη
  have hw0 : x 0 ∈ win1 L ρ := h.supp₁ (subset_tsupport _ h0)
  have hw2 : x 2 ∈ win2 z ρ := h.supp₂ (subset_tsupport _ h2)
  simp only [win1, win2, mem_Ioo] at hw0 hw2
  have ha0 : |x 0| < L / 2 := abs_lt.2 ⟨by linarith, hw0.2⟩
  have ha2 : |x 2| < L / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have ha1 := bdry_coords hx (by decide : (0 : Fin 3) ≠ 2) ha0 ha2 1 (by decide) (by decide)
  rcases abs_eq (half_pos hL).le |>.1 ha1 with h1 | h1
  · have hfx : facePt (L / 2) (x 0, x 2) = x := by
      ext i; fin_cases i <;> simp [h1]
    have hk : (x 0, x 2) ∈ patch L z ρ := ⟨⟨by linarith, hw0.2.le⟩, by dsimp; linarith,
      by dsimp; linarith⟩
    have hn := norm_facePt_sub_edgePt_le hρ hk
    rw [hfx] at hn
    have e1 : (bumpB L z ρ hρ : R3 → ℝ) x = 1 :=
      bump_eq_one (b := bumpB L z ρ hρ) (by change _ ≤ 8 * ρ; linarith)
    rw [hfx, e1, h1, chiN_half hR]
    ring
  · have e1 : (bumpB L z ρ hρ : R3 → ℝ) x = 0 := by
      refine bump_eq_zero_of_coord (b := bumpB L z ρ hρ) 1 ?_
      change 9 * ρ ≤ _
      rw [h1, edgePt_one, abs_of_nonpos (by linarith)]
      linarith
    rw [e1, chiN_zero hR (by rw [h1]; linarith)]
    ring

/-- **The output trace.** On the boundary, `σ₀ · (χ(x₀) θ₁(x₁) θ₂(x₂))` is the swapped edge datum
of `hOut` with the small cut-off. -/
theorem trace_out (hL : 0 < L) (hρ : 0 < ρ) (hρz : 9 * ρ ≤ L / 2 - |z|) {R₀ : ℝ}
    (hR₀ : -L / 2 ≤ R₀) (hR : R₀ < L / 2) (σ₀ : R3 → ℝ) {θ₁ θ₂ : ℝ → ℝ}
    (h : IsPatchTest L z ρ θ₁ θ₂) (x : R3) (hx : IsBoxBdryPoint L x) :
    σ₀ x * (sepTest (chiN L R₀) θ₁ θ₂ ∘ (faceIso 0 true).symm) x =
      (edgeDatum (L / 2) (hOut L σ₀ θ₁ θ₂) (bumpS L z ρ hρ) ∘ swap01) x := by
  rw [sepTest_comp_faceIso0_symm]
  have hz := abs_nonneg z
  have hz1 := le_abs_self z
  have hz2 := neg_abs_le z
  have hx0 := abs_le.1 (hx.1 0)
  have hx1 := abs_le.1 (hx.1 1)
  have hpr : facePrL (swap01 x) = (x 1, x 2) := by
    simp [swap01_apply, Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide)
      (show (2 : Fin 3) ≠ 1 by decide)]
  have hr : hOut L σ₀ θ₁ θ₂ (faceReflect (L / 2) (facePrL (swap01 x))) = 0 := by
    rw [hpr]
    simp only [prodFn, faceReflect]
    rw [eq_zero_of_notMem_win h.supp₁ (fun hm => by simp only [win1, mem_Ioo] at hm; linarith)]
    ring
  simp only [Function.comp_apply, edgeDatum]
  rw [hr, sub_zero, hpr]
  simp only [prodFn]
  by_cases hη : θ₁ (x 1) * θ₂ (x 2) = 0
  · rw [hη]
    have : θ₁ (x 1) = 0 ∨ θ₂ (x 2) = 0 := mul_eq_zero.1 hη
    rcases this with h0 | h0 <;> simp [h0]
  obtain ⟨h0, h2⟩ := mul_ne_zero_iff.1 hη
  have hw0 : x 1 ∈ win1 L ρ := h.supp₁ (subset_tsupport _ h0)
  have hw2 : x 2 ∈ win2 z ρ := h.supp₂ (subset_tsupport _ h2)
  simp only [win1, win2, mem_Ioo] at hw0 hw2
  have ha0 : |x 1| < L / 2 := abs_lt.2 ⟨by linarith, hw0.2⟩
  have ha2 : |x 2| < L / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have ha1 := bdry_coords hx (by decide : (1 : Fin 3) ≠ 2) ha0 ha2 0 (by decide) (by decide)
  rcases abs_eq (half_pos hL).le |>.1 ha1 with h1 | h1
  · have hfx : xN L (x 1, x 2) = x := by
      ext i; fin_cases i <;> simp [h1]
    have hk : (x 1, x 2) ∈ patch L z ρ := ⟨⟨by linarith, hw0.2.le⟩, by dsimp; linarith,
      by dsimp; linarith⟩
    have hn := norm_facePt_sub_edgePt_le hρ hk
    rw [← norm_swap01_sub_edgePt] at hn
    have hfx' : swap01 (facePt (L / 2) (x 1, x 2)) = x := hfx
    rw [hfx'] at hn
    have e1 : (bumpS L z ρ hρ : R3 → ℝ) (swap01 x) = 1 :=
      bump_eq_one (b := bumpS L z ρ hρ) (by rw [norm_swap01_sub_edgePt]; change _ ≤ 6 * ρ; linarith)
    rw [hfx, e1, h1, chiN_half hR]
    ring
  · have e1 : (bumpS L z ρ hρ : R3 → ℝ) (swap01 x) = 0 := by
      refine bump_eq_zero_of_norm (b := bumpS L z ρ hρ) ?_
      rw [norm_swap01_sub_edgePt]
      refine le_trans ?_ (abs_coord_le_norm (x - edgePt L z) 0)
      change 7 * ρ ≤ _
      simp only [PiLp.sub_apply, edgePt_zero]
      rw [h1, abs_of_nonpos (by linarith)]
      linarith
    rw [e1, chiN_zero hR (by rw [h1]; linarith)]
    ring

end Tests

/-! ## Step A for one conductivity -/

section One

variable {L z ρ : ℝ}

theorem vanishesOffPatch_in {σ' : ℝ} (hL : 0 < L) (hσL : σ' < L / 2) (hσ0 : 0 < σ') {η₁ η₂ : ℝ → ℝ}
    (h : IsPatchTest L z ρ η₁ η₂) (hρz : 9 * ρ ≤ L / 2 - |z|) (hρ : 0 < ρ) :
    VanishesOffPatch L {x | x 0 < x 1} (sepTest (chiN L σ') η₁ η₂ ∘ (faceIso 1 true).symm) := by
  intro x hxb hxe hxV
  rw [sepTest_comp_faceIso1_symm]
  by_contra hne
  have hne' := mul_ne_zero_iff.1 hne
  obtain ⟨hχ, h0⟩ := mul_ne_zero_iff.1 hne'.1
  have h2 := hne'.2
  have hw0 : x 0 ∈ win1 L ρ := h.supp₁ (subset_tsupport _ h0)
  have hw2 : x 2 ∈ win2 z ρ := h.supp₂ (subset_tsupport _ h2)
  simp only [win1, win2, mem_Ioo] at hw0 hw2
  have hz1 := le_abs_self z
  have hz2 := neg_abs_le z
  have ha0 : |x 0| < L / 2 := abs_lt.2 ⟨by linarith, hw0.2⟩
  have ha2 : |x 2| < L / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have ha1 := bdry_coords ⟨hxb, hxe⟩ (by decide : (0 : Fin 3) ≠ 2) ha0 ha2 1 (by decide)
    (by decide)
  rcases abs_eq (half_pos hL).le |>.1 ha1 with h1 | h1
  · exact hxV (show x 0 < x 1 by rw [h1]; exact hw0.2)
  · exact hχ (chiN_zero hσL (by rw [h1]; linarith))

theorem vanishesOffPatch_out {σ' : ℝ} (hL : 0 < L) (hσL : σ' < L / 2) (hσ0 : 0 < σ') {θ₁ θ₂ : ℝ → ℝ}
    (h : IsPatchTest L z ρ θ₁ θ₂) (hρz : 9 * ρ ≤ L / 2 - |z|) (hρ : 0 < ρ) :
    VanishesOffPatch L {x | x 1 < x 0} (sepTest (chiN L σ') θ₁ θ₂ ∘ (faceIso 0 true).symm) := by
  intro x hxb hxe hxV
  rw [sepTest_comp_faceIso0_symm]
  by_contra hne
  have hne' := mul_ne_zero_iff.1 hne
  obtain ⟨hχ, h0⟩ := mul_ne_zero_iff.1 hne'.1
  have h2 := hne'.2
  have hw0 : x 1 ∈ win1 L ρ := h.supp₁ (subset_tsupport _ h0)
  have hw2 : x 2 ∈ win2 z ρ := h.supp₂ (subset_tsupport _ h2)
  simp only [win1, win2, mem_Ioo] at hw0 hw2
  have hz1 := le_abs_self z
  have hz2 := neg_abs_le z
  have ha0 : |x 1| < L / 2 := abs_lt.2 ⟨by linarith, hw0.2⟩
  have ha2 : |x 2| < L / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have ha1 := bdry_coords ⟨hxb, hxe⟩ (by decide : (1 : Fin 3) ≠ 2) ha0 ha2 0 (by decide)
    (by decide)
  rcases abs_eq (half_pos hL).le |>.1 ha1 with h1 | h1
  · exact hxV (show x 1 < x 0 by rw [h1]; exact hw0.2)
  · exact hχ (chiN_zero hσL (by rw [h1]; linarith))

theorem contDiff_sepIn (L σ' : ℝ) {η₁ η₂ : ℝ → ℝ} (h : IsPatchTest L z ρ η₁ η₂) :
    ContDiff ℝ ∞ (sepTest (chiN L σ') η₁ η₂ ∘ (faceIso 1 true).symm) :=
  contDiff_comp_faceIso_symm 1 true (contDiff_sepTest (contDiff_chiN L σ') h.smooth₁ h.smooth₂)

theorem contDiff_sepOut (L σ' : ℝ) {θ₁ θ₂ : ℝ → ℝ} (h : IsPatchTest L z ρ θ₁ θ₂) :
    ContDiff ℝ ∞ (sepTest (chiN L σ') θ₁ θ₂ ∘ (faceIso 0 true).symm) :=
  contDiff_comp_faceIso_symm 0 true (contDiff_sepTest (contDiff_chiN L σ') h.smooth₁ h.smooth₂)

/-- The edge-kernel double integral of two data built from the root `σ₀`. -/
def edgeIntegral (L : ℝ) (σ₀ : R3 → ℝ) (θ₁ θ₂ η₁ η₂ : ℝ → ℝ) : ℝ :=
  ∫ y in boxCube 2 L, hOut L σ₀ θ₁ θ₂ (y 0, y 1) *
    (∫ w, gIn L σ₀ η₁ η₂ w * kerN (L / 2) (L / 2) 0 (boxPoint b3 0 (L / 2) y) w) / (2 * Real.pi)

/-- **Step A for one conductivity.** Let `√γ = s` be affine (`a + l·x`) in the layer
`{σ ≤ ‖x‖_∞ ≤ L/2}`, and let `σ₀` be the reference root (`= a + l·x` on the closed box). For
product tests on the two adjacent faces near the edge point `(L/2, L/2, z)`,
`⟨Λ_γ g, h⟩` is the edge-kernel double integral of `σ₀ g`, `σ₀ h`, up to
`K ‖θ₁‖₁‖θ₂‖₁‖η₁‖₁‖η₂‖₁` with `K` independent of the tests. -/
theorem exists_pairing_edge_formula (hL : 0 < L) (hρ : 0 < ρ) (hρz : 9 * ρ ≤ L / 2 - |z|)
    {σ m A c C : ℝ} (hσ0 : 0 < σ) (hσL : σ < L / 2) (hm : 0 < m) (hc : 0 < c)
    {γ s : R3 → ℝ} {a : ℝ} {l : Fin 3 → ℝ} (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C)
    (hs : AffineLayer L σ m A γ s a l) :
    ∃ K, ∀ θ₁ θ₂ η₁ η₂ : ℝ → ℝ, ∀ (hθ : IsPatchTest L z ρ θ₁ θ₂)
      (hη : IsPatchTest L z ρ η₁ η₂),
      |weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
          (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
            (contDiff_one_of_top (contDiff_sepIn L σ hη)))
          (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
            (contDiff_one_of_top (contDiff_sepOut L σ hθ))) -
        edgeIntegral L (refSqrt m A hm (le_of_layer hs) a l) θ₁ θ₂ η₁ η₂| ≤
        K * (((∫ t, |θ₁ t|) * ∫ t, |θ₂ t|) * ((∫ t, |η₁ t|) * ∫ t, |η₂ t|)) := by
  set σ₀ := refSqrt m A hm (le_of_layer hs) a l with hσ₀
  have hσ₀s : ContDiff ℝ ∞ σ₀ := contDiff_refSqrt m A hm _ a l
  have hm2 : 0 < m / 2 := half_pos hm
  set c' := min c ((m / 2) ^ 2)
  set C' := max C ((A + m) ^ 2)
  have hc' : 0 < c' := lt_min hc (by positivity)
  have hmA := le_of_layer hs
  have hs' : AffineLayer L σ (m / 2) (A + m) γ s a l :=
    affineLayer_mono hs le_rfl (by linarith) (by linarith)
  have hs0 := refSqrt_layer hL hs hσL.le hm
  have hs0' : AffineLayer L σ (m / 2) (A + m) (fun x => σ₀ x ^ 2) σ₀ a l :=
    affineLayer_mono hs0 hσ0.le le_rfl le_rfl
  have hb' : ∀ x, c' ≤ γ x ∧ γ x ≤ C' := fun x =>
    ⟨(min_le_left _ _).trans (hb x).1, (hb x).2.trans (le_max_left _ _)⟩
  have hγ0 : Continuous fun x => σ₀ x ^ 2 := hσ₀s.continuous.pow 2
  have hσb := refSqrt_bnd m A hm hmA a l
  have hb0 : ∀ x, c' ≤ σ₀ x ^ 2 ∧ σ₀ x ^ 2 ≤ C' := fun x => by
    obtain ⟨h1, h2⟩ := hσb x
    refine ⟨(min_le_right _ _).trans (pow_le_pow_left₀ hm2.le h1 2),
      le_trans ?_ (le_max_right _ _)⟩
    exact pow_le_pow_left₀ (hm2.le.trans h1) (h2.trans (by linarith)) 2
  have hcC : c' ≤ C' := (min_le_left _ _).trans ((hb 0).1.trans ((hb 0).2.trans (le_max_left _ _)))
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_laplace_edge_formula (z := z) hL hρ hρz
  set B := A + m / 2
  have hB : ∀ x, |σ₀ x| ≤ B := fun x => by
    rw [abs_of_pos (hm2.trans_le (hσb x).1)]; exact (hσb x).2
  refine ⟨(C' - c') * faceK L σ (A + m) c' ^ 2 + K₀ * B ^ 2,
    fun θ₁ θ₂ η₁ η₂ hθ hη => ?_⟩
  set Nθ := (∫ t, |θ₁ t|) * ∫ t, |θ₂ t|
  set Nη := (∫ t, |η₁ t|) * ∫ t, |η₂ t|
  have hNθ : 0 ≤ Nθ := mul_nonneg (integral_nonneg fun _ => abs_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _)
  have hNη : 0 ≤ Nη := mul_nonneg (integral_nonneg fun _ => abs_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _)
  have hz1 := le_abs_self z
  have hz2 := neg_abs_le z
  -- the remainder (piece P4)
  have hrem := abs_remainder_le_L1_faces hL hc' hm2 hγ hγ0 hb' hb0 hs' hs0' (R₀ := σ) le_rfl
    (by linarith) hσL 1 0 (a₁ := L / 2 - 2 * ρ) (b₁ := L / 2) (a₂ := z - 2 * ρ) (b₂ := z + 2 * ρ)
    (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
    ((contDiff_chiN L σ).of_le (by simp)) (hη.smooth₁.of_le (by simp)) (hη.smooth₂.of_le (by simp))
    (fun t ht => chiN_zero hσL ht) (chiN_half hσL)
    (fun t ht => eq_zero_of_notMem_win hη.supp₁ fun hm' => by
      simp only [win1, mem_Ioo] at hm'; rcases ht with ht | ht <;> linarith)
    (fun t ht => eq_zero_of_notMem_win hη.supp₂ fun hm' => by
      simp only [win2, mem_Ioo] at hm'; rcases ht with ht | ht <;> linarith)
    (a₁' := L / 2 - 2 * ρ) (b₁' := L / 2) (a₂' := z - 2 * ρ) (b₂' := z + 2 * ρ)
    (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
    ((contDiff_chiN L σ).of_le (by simp)) (hθ.smooth₁.of_le (by simp)) (hθ.smooth₂.of_le (by simp))
    (fun t ht => chiN_zero hσL ht) (chiN_half hσL)
    (fun t ht => eq_zero_of_notMem_win hθ.supp₁ fun hm' => by
      simp only [win1, mem_Ioo] at hm'; rcases ht with ht | ht <;> linarith)
    (fun t ht => eq_zero_of_notMem_win hθ.supp₂ fun hm' => by
      simp only [win2, mem_Ioo] at hm'; rcases ht with ht | ht <;> linarith)
  -- the reference gauge (piece P5)
  have hDN : Disjoint {x : R3 | x 0 < x 1} {x : R3 | x 1 < x 0} :=
    Set.disjoint_left.2 fun x h1 h2 => by simp only [mem_ofPred_eq] at h1 h2; linarith
  have hgauge := pairing_eq_reference_gauge_embH1 hL hc' hm2 hγ0 hb0 hs0 hDN
    (contDiff_sepIn L σ hη) (contDiff_sepOut L σ hθ)
    (vanishesOffPatch_in hL hσL hσ0 hη hρz hρ) (vanishesOffPatch_out hL hσL hσ0 hθ hρz hρ)
  -- the traces: edge data
  have hf1 : ContDiff ℝ ∞ fun w => σ₀ (facePt (L / 2) w) := hσ₀s.comp (contDiff_facePt _)
  have hf2 : ContDiff ℝ ∞ fun u => σ₀ (xN L u) :=
    hσ₀s.comp ((swap01 : R3 ≃ₗᵢ[ℝ] R3).toContinuousLinearEquiv.contDiff.comp (contDiff_facePt _))
  have hgi := hη.contDiff hf1
  have hho := hθ.contDiff hf2
  have hu2 : ContDiff ℝ 2 fun x => σ₀ x * (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm) x :=
    (hσ₀s.mul (contDiff_sepIn L σ hη)).of_le (by simp)
  have hv2 : ContDiff ℝ 2 fun x => σ₀ x * (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm) x :=
    (hσ₀s.mul (contDiff_sepOut L σ hθ)).of_le (by simp)
  have he2 : ContDiff ℝ 2 (edgeDatum (L / 2) (gIn L σ₀ η₁ η₂) (bumpB L z ρ hρ)) :=
    (contDiff_edgeDatum hgi (bumpB L z ρ hρ).contDiff).of_le (by simp)
  have he2' : ContDiff ℝ 2 (edgeDatum (L / 2) (hOut L σ₀ θ₁ θ₂) (bumpS L z ρ hρ) ∘ swap01) :=
    contDiff_comp_faceIso 1 true ((contDiff_edgeDatum hho (bumpS L z ρ hρ).contDiff).of_le
      (by simp))
  have htr := weakAnisoDtNPairing_congr_bdry hL one_pos (continuous_isoMat3 continuous_const)
    (isAnisoElliptic_isoMat3 one_bounds) hu2 he2 hv2 he2'
    (trace_in hL hρ hρz (by linarith) hσL σ₀ hη) (trace_out hL hρ hρz (by linarith) hσL σ₀ hθ)
  have hlap := hK₀ (gIn L σ₀ η₁ η₂) (hOut L σ₀ θ₁ θ₂) hgi hho (hη.hasCompactSupport _)
    (hθ.hasCompactSupport _) (hη.tsupport_subset _) (hθ.tsupport_subset _) (hη.lt _) (hθ.lt _)
  have hLg := hη.integral_abs_prodFn_le hf1 (fun w => hB _)
  have hLh := hθ.integral_abs_prodFn_le hf2 (fun w => hB _)
  -- assemble
  have e1 : weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
      (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
        (contDiff_one_of_top (contDiff_sepIn L σ hη)))
      (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
        (contDiff_one_of_top (contDiff_sepOut L σ hθ))) =
      weakAnisoDtNPairing hL hc' (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb')
      (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
        (contDiff_one_of_top (contDiff_sepIn L σ hη)))
      (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
        (contDiff_one_of_top (contDiff_sepOut L σ hθ))) :=
    weakAnisoDtNPairing_bounds_indep hL hc hc' _ _ _ _ _
  have e2 : weakAnisoDtNPairing hL hc' (continuous_isoMat3 hγ0) (isAnisoElliptic_isoMat3 hb0)
      (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
        (contDiff_one_of_top (contDiff_sepIn L σ hη)))
      (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
        (contDiff_one_of_top (contDiff_sepOut L σ hθ))) =
      D1 hL (embH1 L hL (edgeDatum (L / 2) (gIn L σ₀ η₁ η₂) (bumpB L z ρ hρ))
            ((contDiff_edgeDatum hgi (bumpB L z ρ hρ).contDiff).of_le (by simp)))
          (embH1 L hL (edgeDatum (L / 2) (hOut L σ₀ θ₁ θ₂) (bumpS L z ρ hρ) ∘ swap01)
            (contDiff_comp_faceIso 1 true
              ((contDiff_edgeDatum hho (bumpS L z ρ hρ).contDiff).of_le (by simp)))) := by
    rw [hgauge]
    exact htr
  have hrem' := hrem
  rw [← e1] at hrem'
  rw [e2] at hrem'
  have hfL : (C' - c') * ((faceK L σ (A + m) c' * faceL1 L θ₁ θ₂) *
      (faceK L σ (A + m) c' * faceL1 L η₁ η₂)) ≤
        (C' - c') * faceK L σ (A + m) c' ^ 2 * (Nθ * Nη) := by
    have h1 := hθ.faceL1_le
    have h2 := hη.faceL1_le
    have h3 := faceL1_nonneg L θ₁ θ₂
    have h4 := faceL1_nonneg L η₁ η₂
    have hCc : 0 ≤ C' - c' := by linarith
    have : faceL1 L θ₁ θ₂ * faceL1 L η₁ η₂ ≤ Nθ * Nη := mul_le_mul h1 h2 h4 hNθ
    calc _ = (C' - c') * faceK L σ (A + m) c' ^ 2 * (faceL1 L θ₁ θ₂ * faceL1 L η₁ η₂) := by ring
      _ ≤ _ := by gcongr
  have hlap' : K₀ * (∫ w, |gIn L σ₀ η₁ η₂ w|) * (∫ w, |hOut L σ₀ θ₁ θ₂ w|) ≤
      K₀ * B ^ 2 * (Nθ * Nη) := by
    have hg0 : 0 ≤ ∫ w, |gIn L σ₀ η₁ η₂ w| := integral_nonneg fun _ => abs_nonneg _
    calc K₀ * (∫ w, |gIn L σ₀ η₁ η₂ w|) * (∫ w, |hOut L σ₀ θ₁ θ₂ w|) ≤
        K₀ * (B * Nη) * (B * Nθ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLg hK₀0) hLh
            (integral_nonneg fun _ => abs_nonneg _) (mul_nonneg hK₀0 (hg0.trans hLg))
      _ = _ := by ring
  have hT : edgeIntegral L σ₀ θ₁ θ₂ η₁ η₂ = ∫ y in boxCube 2 L, hOut L σ₀ θ₁ θ₂ (y 0, y 1) *
      (∫ w, gIn L σ₀ η₁ η₂ w * kerN (L / 2) (L / 2) 0 (boxPoint b3 0 (L / 2) y) w) /
        (2 * Real.pi) := rfl
  rw [hT]
  exact (abs_sub_le _ _ _).trans ((add_le_add (hrem'.trans hfL) (hlap.trans hlap')).trans_eq
    (by ring))

end One

/-! ## Two conductivities: the edge-kernel bound (step A complete) -/

section Two

variable {L z ρ : ℝ}

/-- The single-conductivity edge kernel `σ₀(x) σ₀(w) kerN(x, w) / 2π`, `x = (L/2, y)`. -/
def edgeE (L : ℝ) (σ₀ : R3 → ℝ) (y w : ℝ × ℝ) : ℝ :=
  σ₀ (xN L y) * σ₀ (facePt (L / 2) w) * kerN (L / 2) (L / 2) 0 (xN L y) w / (2 * Real.pi)

/-- The step-B kernel: `(s₁(x)s₁(w) − s₂(x)s₂(w)) kerN(x, w) / 2π`, `x = (L/2, y)`. -/
def edgeF (L : ℝ) (a₁ a₂ : ℝ) (l₁ l₂ : Fin 3 → ℝ) (y w : ℝ × ℝ) : ℝ :=
  (affineFn a₁ l₁ (xN L y) * affineFn a₁ l₁ (facePt (L / 2) w) -
      affineFn a₂ l₂ (xN L y) * affineFn a₂ l₂ (facePt (L / 2) w)) *
    kerN (L / 2) (L / 2) 0 (xN L y) w / (2 * Real.pi)

theorem edgeF_eq (L a₁ a₂ : ℝ) (l₁ l₂ : Fin 3 → ℝ) (y w : ℝ × ℝ) :
    edgeF L a₁ a₂ l₁ l₂ y w = edgeE L (affineFn a₁ l₁) y w - edgeE L (affineFn a₂ l₂) y w := by
  unfold edgeF edgeE; ring

theorem continuous_xN (L : ℝ) : Continuous (xN L) :=
  (swap01 : R3 ≃ₗᵢ[ℝ] R3).continuous.comp (contDiff_facePt (L / 2) (n := 0)).continuous

theorem continuousAt_kerN_xN {y w : ℝ × ℝ} (hw : w.1 < L / 2) :
    ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => kerN (L / 2) (L / 2) 0 (xN L z.1) z.2) (y, w) := by
  have hxN : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => xN L z.1 :=
    (continuous_xN L).comp continuous_fst
  have hfp : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => facePt (L / 2 + 0) z.2 :=
    (contDiff_facePt (L / 2 + 0) (n := 0)).continuous.comp continuous_snd
  have hne : xN L y - facePt (L / 2 + 0) w ≠ 0 := by
    intro h0
    have := congrArg (fun v : R3 => v 0) h0
    simp at this
    linarith
  unfold kerN
  refine ContinuousAt.div ?_ (((hxN.sub hfp).norm.pow 5).continuousAt)
    (pow_ne_zero _ (norm_ne_zero_iff.2 hne))
  have h1 : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => xN L z.1 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hxN
  exact ((continuous_const.mul (continuous_const.sub h1)).mul
    ((continuous_fst.comp continuous_snd).sub continuous_const)).continuousAt

theorem continuousOn_edgeE (L : ℝ) {σ₀ : R3 → ℝ} (hσ : Continuous σ₀) :
    ContinuousOn (Function.uncurry (edgeE L σ₀)) {z | z.2.1 < L / 2} := by
  intro z hz
  have hxN : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => xN L z.1 :=
    (continuous_xN L).comp continuous_fst
  have hfp : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => facePt (L / 2) z.2 :=
    (contDiff_facePt (L / 2) (n := 0)).continuous.comp continuous_snd
  refine ContinuousAt.continuousWithinAt ?_
  have hk := continuousAt_kerN_xN (L := L) (y := z.1) (w := z.2) hz
  have hP : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      σ₀ (xN L z.1) * σ₀ (facePt (L / 2) z.2) := (hσ.comp hxN).mul (hσ.comp hfp)
  exact (hP.continuousAt.mul hk).div_const _

theorem continuousOn_edgeF (L a₁ a₂ : ℝ) (l₁ l₂ : Fin 3 → ℝ) :
    ContinuousOn (Function.uncurry (edgeF L a₁ a₂ l₁ l₂)) {z | z.2.1 < L / 2} := by
  have h := (continuousOn_edgeE L (contDiff_affineFn a₁ l₁).continuous).sub
    (continuousOn_edgeE L (contDiff_affineFn a₂ l₂).continuous)
  refine h.congr fun z _ => ?_
  simp only [Pi.sub_apply]
  exact edgeF_eq L a₁ a₂ l₁ l₂ z.1 z.2

theorem continuous_mul_of_tsupport {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {U : Set X}
    (hf : Continuous f) (hU : IsOpen U) (hg : ContinuousOn g U) (hfU : tsupport f ⊆ U) :
    Continuous fun x => f x * g x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact hf.continuousAt.mul (hg.continuousAt (hU.mem_nhds hx))
  · have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hfU h)
    have h1 : (fun x => f x * g x) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := h0.mono fun y hy => by
      simp only [Pi.zero_apply] at hy; simp [hy]
    have h2 : f x = 0 := h0.self_of_nhds
    refine (continuousAt_const (y := (0 : ℝ))).congr (h1.symm.trans ?_)
    simp

theorem tsupport_prodTest_subset (θ₁ θ₂ η₁ η₂ : ℝ → ℝ) :
    tsupport (prodTest θ₁ θ₂ η₁ η₂) ⊆
      (tsupport θ₁ ×ˢ tsupport θ₂) ×ˢ (tsupport η₁ ×ˢ tsupport η₂) := by
  refine closure_minimal (fun z hz => ?_) (((isClosed_tsupport _).prod (isClosed_tsupport _)).prod
    ((isClosed_tsupport _).prod (isClosed_tsupport _)))
  have hz' : prodTest θ₁ θ₂ η₁ η₂ z ≠ 0 := hz
  simp only [prodTest, ne_eq, mul_eq_zero, not_or] at hz'
  exact ⟨⟨subset_tsupport _ hz'.1.1, subset_tsupport _ hz'.1.2⟩,
    subset_tsupport _ hz'.2.1, subset_tsupport _ hz'.2.2⟩

variable {θ₁ θ₂ η₁ η₂ : ℝ → ℝ}

theorem continuous_prodTest (hθ : IsPatchTest L z ρ θ₁ θ₂) (hη : IsPatchTest L z ρ η₁ η₂) :
    Continuous (prodTest θ₁ θ₂ η₁ η₂) := by
  unfold prodTest
  exact ((hθ.smooth₁.continuous.comp (continuous_fst.comp continuous_fst)).mul
    (hθ.smooth₂.continuous.comp (continuous_snd.comp continuous_fst))).mul
    ((hη.smooth₁.continuous.comp (continuous_fst.comp continuous_snd)).mul
    (hη.smooth₂.continuous.comp (continuous_snd.comp continuous_snd)))

theorem hasCompactSupport_prodTest (hθ : IsPatchTest L z ρ θ₁ θ₂)
    (hη : IsPatchTest L z ρ η₁ η₂) : HasCompactSupport (prodTest θ₁ θ₂ η₁ η₂) :=
  ((hθ.hasCompactSupport₁.prod hθ.hasCompactSupport₂).prod
    (hη.hasCompactSupport₁.prod hη.hasCompactSupport₂)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_prodTest_subset θ₁ θ₂ η₁ η₂)

theorem integrable_prodTest_mul_edgeE {σ₀ : R3 → ℝ} (hσ : Continuous σ₀)
    (hθ : IsPatchTest L z ρ θ₁ θ₂) (hη : IsPatchTest L z ρ η₁ η₂) :
    Integrable fun z : (ℝ × ℝ) × (ℝ × ℝ) => prodTest θ₁ θ₂ η₁ η₂ z * edgeE L σ₀ z.1 z.2 := by
  have hU : IsOpen {z : (ℝ × ℝ) × (ℝ × ℝ) | z.2.1 < L / 2} :=
    isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
  have hsub : tsupport (prodTest θ₁ θ₂ η₁ η₂) ⊆ {z | z.2.1 < L / 2} := fun z hz =>
    (hη.supp₁ (tsupport_prodTest_subset θ₁ θ₂ η₁ η₂ hz).2.1).2
  exact (continuous_mul_of_tsupport (continuous_prodTest hθ hη) hU (continuousOn_edgeE L hσ)
    hsub).integrable_of_hasCompactSupport ((hasCompactSupport_prodTest hθ hη).mul_right)

theorem win1_bound (hρz : 9 * ρ ≤ L / 2 - |z|) (hρ : 0 < ρ) {t : ℝ} (ht : t ∈ win1 L ρ) :
    |t| < L / 2 := by
  have hz := abs_nonneg z
  obtain ⟨h1, h2⟩ := ht
  rw [abs_lt]; constructor <;> linarith

theorem win2_bound (hρz : 9 * ρ ≤ L / 2 - |z|) (hρ : 0 < ρ) {t : ℝ} (ht : t ∈ win2 z ρ) :
    |t| < L / 2 := by
  have h1 := neg_abs_le z
  have h2 := le_abs_self z
  obtain ⟨h3, h4⟩ := ht
  rw [abs_lt]; constructor <;> linarith

/-- **The edge integral in step-B form**, one conductivity. -/
theorem edgeIntegral_eq (hρz : 9 * ρ ≤ L / 2 - |z|) (hρ : 0 < ρ) {σ₀ : R3 → ℝ}
    (hσ : Continuous σ₀) (hθ : IsPatchTest L z ρ θ₁ θ₂) (hη : IsPatchTest L z ρ η₁ η₂) :
    edgeIntegral L σ₀ θ₁ θ₂ η₁ η₂ = ∫ z, prodTest θ₁ θ₂ η₁ η₂ z * edgeE L σ₀ z.1 z.2 := by
  set G : ℝ × ℝ → ℝ := fun p => hOut L σ₀ θ₁ θ₂ p *
    (∫ w, gIn L σ₀ η₁ η₂ w * kerN (L / 2) (L / 2) 0 (xN L p) w) / (2 * Real.pi) with hGdef
  have h1 : edgeIntegral L σ₀ θ₁ θ₂ η₁ η₂ = ∫ y : Fin 2 → ℝ, G (MeasurableEquiv.finTwoArrow y) := by
    unfold edgeIntegral
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [hGdef, MeasurableEquiv.finTwoArrow_apply, boxPoint_eq_xN]
    · intro y hy
      have hO : hOut L σ₀ θ₁ θ₂ (y 0, y 1) = 0 := by
        simp only [hOut, prodFn, mul_eq_zero]
        right
        simp only [boxCube, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hy
        obtain ⟨i, hi⟩ := hy
        fin_cases i
        · left
          refine eq_zero_of_notMem_win hθ.supp₁ fun ht => hi ?_
          have := win1_bound hρz hρ ht
          rw [abs_lt] at this
          exact ⟨by simp; linarith [this.1], this.2.le⟩
        · right
          refine eq_zero_of_notMem_win hθ.supp₂ fun ht => hi ?_
          have := win2_bound hρz hρ ht
          rw [abs_lt] at this
          exact ⟨by simp; linarith [this.1], this.2.le⟩
      rw [hO, zero_mul, zero_div]
  have h2 : ∫ y : Fin 2 → ℝ, G (MeasurableEquiv.finTwoArrow y) = ∫ p, G p :=
    (volume_preserving_finTwoArrow ℝ).integral_comp' G
  have hint := integrable_prodTest_mul_edgeE hσ hθ hη (L := L) (z := z) (ρ := ρ)
  have hint' : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => prodTest θ₁ θ₂ η₁ η₂ z *
      edgeE L σ₀ z.1 z.2) ((volume : Measure (ℝ × ℝ)).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hint
  have h3 := integral_prod _ hint'
  rw [← Measure.volume_eq_prod] at h3
  rw [h1, h2, h3]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  symm
  calc ∫ w, prodTest θ₁ θ₂ η₁ η₂ (p, w) * edgeE L σ₀ p w
      = ∫ w, (σ₀ (xN L p) * (θ₁ p.1 * θ₂ p.2) / (2 * Real.pi)) *
          (σ₀ (facePt (L / 2) w) * (η₁ w.1 * η₂ w.2) * kerN (L / 2) (L / 2) 0 (xN L p) w) :=
        integral_congr_ae (ae_of_all _ fun w => by simp only [prodTest, edgeE]; ring)
    _ = (σ₀ (xN L p) * (θ₁ p.1 * θ₂ p.2) / (2 * Real.pi)) *
          ∫ w, σ₀ (facePt (L / 2) w) * (η₁ w.1 * η₂ w.2) * kerN (L / 2) (L / 2) 0 (xN L p) w :=
        integral_const_mul _ _
    _ = G p := by simp only [hGdef, hOut, gIn, prodFn]; ring

theorem supNorm3_xN_le (hL : 0 < L) {y : ℝ × ℝ} (h1 : |y.1| ≤ L / 2) (h2 : |y.2| ≤ L / 2) :
    supNorm3 (xN L y) ≤ L / 2 := by
  simp only [supNorm3, xN_zero, xN_one, xN_two]
  exact max_le (abs_of_pos (half_pos hL)).le (max_le h1 h2)

theorem supNorm3_facePt_le (hL : 0 < L) {w : ℝ × ℝ} (h1 : |w.1| ≤ L / 2) (h2 : |w.2| ≤ L / 2) :
    supNorm3 (facePt (L / 2) w) ≤ L / 2 := by
  simp only [supNorm3, facePt_zero, facePt_one, facePt_two]
  exact max_le h1 (max_le (abs_of_pos (half_pos hL)).le h2)

/-- **From the two edge integrals to the step-B integral.** On the patch the reference roots are
the affine functions, so the difference of the two edge integrals is `∫ prodTest · edgeF`. -/
theorem edgeIntegral_sub_eq (hL : 0 < L) (hρz : 9 * ρ ≤ L / 2 - |z|) (hρ : 0 < ρ)
    {σ₁ σ₂ : R3 → ℝ} (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂) {a₁ a₂ : ℝ}
    {l₁ l₂ : Fin 3 → ℝ}
    (h₁ : ∀ x, supNorm3 x ≤ L / 2 → σ₁ x = affineFn a₁ l₁ x)
    (h₂ : ∀ x, supNorm3 x ≤ L / 2 → σ₂ x = affineFn a₂ l₂ x)
    (hθ : IsPatchTest L z ρ θ₁ θ₂) (hη : IsPatchTest L z ρ η₁ η₂) :
    edgeIntegral L σ₁ θ₁ θ₂ η₁ η₂ - edgeIntegral L σ₂ θ₁ θ₂ η₁ η₂ =
      ∫ z, prodTest θ₁ θ₂ η₁ η₂ z * edgeF L a₁ a₂ l₁ l₂ z.1 z.2 := by
  rw [edgeIntegral_eq hρz hρ hσ₁ hθ hη, edgeIntegral_eq hρz hρ hσ₂ hθ hη,
    ← integral_sub (integrable_prodTest_mul_edgeE hσ₁ hθ hη)
      (integrable_prodTest_mul_edgeE hσ₂ hθ hη)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  by_cases hq : prodTest θ₁ θ₂ η₁ η₂ q = 0
  · simp [hq]
  have hq' := hq
  simp only [prodTest, mul_eq_zero, not_or] at hq'
  obtain ⟨⟨ha, hb⟩, hc, hd⟩ := hq'
  have e1 := (win1_bound hρz hρ (hθ.supp₁ (subset_tsupport _ ha))).le
  have e2 := (win2_bound hρz hρ (hθ.supp₂ (subset_tsupport _ hb))).le
  have e3 := (win1_bound hρz hρ (hη.supp₁ (subset_tsupport _ hc))).le
  have e4 := (win2_bound hρz hρ (hη.supp₂ (subset_tsupport _ hd))).le
  have hx := supNorm3_xN_le hL e1 e2
  have hw := supNorm3_facePt_le hL e3 e4
  simp only [edgeE, edgeF, h₁ _ hx, h₂ _ hx, h₁ _ hw, h₂ _ hw]
  ring

theorem norm_sub_edgePt_lt {x : R3} (hρ : 0 < ρ) (h0 : |x 0 - L / 2| < 2 * ρ)
    (h1 : |x 1 - L / 2| < 2 * ρ) (h2 : |x 2 - z| < 2 * ρ) (h1' : x 0 = L / 2 ∨ x 1 = L / 2) :
    ‖x - edgePt L z‖ < 5 * ρ := by
  refine (norm_le_sum_abs3 _).trans_lt ?_
  simp only [PiLp.sub_apply, edgePt_zero, edgePt_one, edgePt_two]
  rcases h1' with h | h
  · rw [h, sub_self, abs_zero]; linarith
  · rw [h, sub_self, abs_zero]; linarith

/-- The `x₁ = L/2` test vanishes off any patch containing the half-disc of radius `5ρ` of that
face at the edge point. -/
theorem vanishesOffPatch_in_of {σ' r : ℝ} (hL : 0 < L) (hσL : σ' < L / 2) (hσ0 : 0 < σ')
    (h : IsPatchTest L z ρ η₁ η₂) (hρz : 9 * ρ ≤ L / 2 - |z|) (hρ : 0 < ρ) (hr : 5 * ρ ≤ r)
    {V : Set R3} (hV : ∀ x, IsBoxBdryPoint L x → x 1 = L / 2 → x 0 < L / 2 →
      ‖x - edgePt L z‖ < r → x ∈ V) :
    VanishesOffPatch L V (sepTest (chiN L σ') η₁ η₂ ∘ (faceIso 1 true).symm) := by
  intro x hxb hxe hxV
  rw [sepTest_comp_faceIso1_symm]
  by_contra hne
  have hne' := mul_ne_zero_iff.1 hne
  obtain ⟨hχ, h0⟩ := mul_ne_zero_iff.1 hne'.1
  have h2 := hne'.2
  have hw0 : x 0 ∈ win1 L ρ := h.supp₁ (subset_tsupport _ h0)
  have hw2 : x 2 ∈ win2 z ρ := h.supp₂ (subset_tsupport _ h2)
  simp only [win1, win2, mem_Ioo] at hw0 hw2
  have hz1 := le_abs_self z
  have hz2 := neg_abs_le z
  have ha0 : |x 0| < L / 2 := abs_lt.2 ⟨by linarith, hw0.2⟩
  have ha2 : |x 2| < L / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have ha1 := bdry_coords ⟨hxb, hxe⟩ (by decide : (0 : Fin 3) ≠ 2) ha0 ha2 1 (by decide)
    (by decide)
  rcases abs_eq (half_pos hL).le |>.1 ha1 with h1 | h1
  · refine hxV (hV x ⟨hxb, hxe⟩ h1 hw0.2 ?_)
    refine (norm_sub_edgePt_lt hρ (abs_lt.2 ⟨by linarith, by linarith⟩)
      (by rw [h1, sub_self, abs_zero]; linarith) (abs_lt.2 ⟨by linarith, by linarith⟩)
      (Or.inr h1)).trans_le hr
  · exact hχ (chiN_zero hσL (by rw [h1]; linarith))

/-- The `x₀ = L/2` test vanishes off any patch containing the half-disc of radius `5ρ` of that
face at the edge point. -/
theorem vanishesOffPatch_out_of {σ' r : ℝ} (hL : 0 < L) (hσL : σ' < L / 2) (hσ0 : 0 < σ')
    (h : IsPatchTest L z ρ θ₁ θ₂) (hρz : 9 * ρ ≤ L / 2 - |z|) (hρ : 0 < ρ) (hr : 5 * ρ ≤ r)
    {V : Set R3} (hV : ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → x 1 < L / 2 →
      ‖x - edgePt L z‖ < r → x ∈ V) :
    VanishesOffPatch L V (sepTest (chiN L σ') θ₁ θ₂ ∘ (faceIso 0 true).symm) := by
  intro x hxb hxe hxV
  rw [sepTest_comp_faceIso0_symm]
  by_contra hne
  have hne' := mul_ne_zero_iff.1 hne
  obtain ⟨hχ, h0⟩ := mul_ne_zero_iff.1 hne'.1
  have h2 := hne'.2
  have hw0 : x 1 ∈ win1 L ρ := h.supp₁ (subset_tsupport _ h0)
  have hw2 : x 2 ∈ win2 z ρ := h.supp₂ (subset_tsupport _ h2)
  simp only [win1, win2, mem_Ioo] at hw0 hw2
  have hz1 := le_abs_self z
  have hz2 := neg_abs_le z
  have ha0 : |x 1| < L / 2 := abs_lt.2 ⟨by linarith, hw0.2⟩
  have ha2 : |x 2| < L / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have ha1 := bdry_coords ⟨hxb, hxe⟩ (by decide : (1 : Fin 3) ≠ 2) ha0 ha2 0 (by decide)
    (by decide)
  rcases abs_eq (half_pos hL).le |>.1 ha1 with h1 | h1
  · refine hxV (hV x ⟨hxb, hxe⟩ h1 hw0.2 ?_)
    refine (norm_sub_edgePt_lt hρ (by rw [h1, sub_self, abs_zero]; linarith)
      (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
      (Or.inl h1)).trans_le hr
  · exact hχ (chiN_zero hσL (by rw [h1]; linarith))

/-- **Step A, two conductivities.** Equal local data on the two half-discs give the bound of the
step-B integral of the edge kernel `edgeF` by the four `L¹` norms, uniformly in the tests. -/
theorem exists_edgeF_product_bound (hL : 0 < L) (hρ : 0 < ρ) (hρz : 9 * ρ ≤ L / 2 - |z|)
    {σ m A c C r : ℝ} (hσ0 : 0 < σ) (hσL : σ < L / 2) (hm : 0 < m) (hc : 0 < c) (hr : 5 * ρ ≤ r)
    {γ₁ γ₂ s₁ s₂ : R3 → ℝ} {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
    (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
    (hs₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁) (hs₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂)
    {V_D V_N : Set R3}
    (hD : ∀ x, IsBoxBdryPoint L x → x 1 = L / 2 → x 0 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_D)
    (hN : ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → x 1 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_N)
    (hdata : LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
      (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N 0) :
    ∃ K, ∀ θ₁ θ₂ η₁ η₂ : ℝ → ℝ, IsPatchTest L z ρ θ₁ θ₂ → IsPatchTest L z ρ η₁ η₂ →
      |∫ q, prodTest θ₁ θ₂ η₁ η₂ q * edgeF L a₁ a₂ l₁ l₂ q.1 q.2| ≤
        K * (((∫ t, |θ₁ t|) * ∫ t, |θ₂ t|) * ((∫ t, |η₁ t|) * ∫ t, |η₂ t|)) := by
  obtain ⟨K₁, hK₁⟩ := exists_pairing_edge_formula hL hρ hρz hσ0 hσL hm hc hγ₁ hb₁ hs₁
  obtain ⟨K₂, hK₂⟩ := exists_pairing_edge_formula hL hρ hρz hσ0 hσL hm hc hγ₂ hb₂ hs₂
  refine ⟨K₁ + K₂, fun θ₁ θ₂ η₁ η₂ hθ hη => ?_⟩
  have e1 := hK₁ θ₁ θ₂ η₁ η₂ hθ hη
  have e2 := hK₂ θ₁ θ₂ η₁ η₂ hθ hη
  have hd := hdata _ _ (contDiff_sepIn L σ hη) (contDiff_sepOut L σ hθ)
    (vanishesOffPatch_in_of hL hσL hσ0 hη hρz hρ hr hD)
    (vanishesOffPatch_out_of hL hσL hσ0 hθ hρz hρ hr hN)
  rw [zero_mul, zero_mul] at hd
  have hσ₁ := (contDiff_refSqrt m A hm (le_of_layer hs₁) a₁ l₁).continuous
  have hσ₂ := (contDiff_refSqrt m A hm (le_of_layer hs₂) a₂ l₂).continuous
  rw [← edgeIntegral_sub_eq hL hρz hρ hσ₁ hσ₂ (fun x hx => refSqrt_eq hL hs₁ hσL.le hm hx)
    (fun x hx => refSqrt_eq hL hs₂ hσL.le hm hx) hθ hη]
  set N := ((∫ t, |θ₁ t|) * ∫ t, |θ₂ t|) * ((∫ t, |η₁ t|) * ∫ t, |η₂ t|)
  set P₁ := weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
    (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
      (contDiff_one_of_top (contDiff_sepIn L σ hη)))
    (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
      (contDiff_one_of_top (contDiff_sepOut L σ hθ)))
  set P₂ := weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
    (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
      (contDiff_one_of_top (contDiff_sepIn L σ hη)))
    (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
      (contDiff_one_of_top (contDiff_sepOut L σ hθ)))
  set E₁ := edgeIntegral L (refSqrt m A hm (le_of_layer hs₁) a₁ l₁) θ₁ θ₂ η₁ η₂
  set E₂ := edgeIntegral L (refSqrt m A hm (le_of_layer hs₂) a₂ l₂) θ₁ θ₂ η₁ η₂
  have hP : |P₁ - P₂| ≤ 0 := hd
  have h1 : |P₁ - E₁| ≤ K₁ * N := e1
  have h2 : |P₂ - E₂| ≤ K₂ * N := e2
  calc |E₁ - E₂| = |(P₁ - P₂) - (P₁ - E₁) + (P₂ - E₂)| := by ring_nf
    _ ≤ |P₁ - P₂| + |P₁ - E₁| + |P₂ - E₂| := by
        have := abs_sub (P₁ - P₂) (P₁ - E₁)
        have := abs_add_le (P₁ - P₂ - (P₁ - E₁)) (P₂ - E₂)
        linarith
    _ ≤ 0 + K₁ * N + K₂ * N := by gcongr
    _ = (K₁ + K₂) * N := by ring

/-- **Step A + B: the pointwise edge-kernel bound** required by `layers_eq_of_edge_bound`. -/
theorem edge_kernel_bound (hρ : 0 < ρ)
    {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ} {K : ℝ}
    (hK : ∀ θ₁ θ₂ η₁ η₂ : ℝ → ℝ, IsPatchTest L z ρ θ₁ θ₂ → IsPatchTest L z ρ η₁ η₂ →
      |∫ q, prodTest θ₁ θ₂ η₁ η₂ q * edgeF L a₁ a₂ l₁ l₂ q.1 q.2| ≤
        K * (((∫ t, |θ₁ t|) * ∫ t, |θ₂ t|) * ((∫ t, |η₁ t|) * ∫ t, |η₂ t|)))
    (y w : ℝ × ℝ) (hy : y.1 < L / 2) (hw : w.1 < L / 2) (hyd : dist y (L / 2, z) < ρ)
    (hwd : dist w (L / 2, z) < ρ) :
    |(affineFn a₁ l₁ (xN L y) * affineFn a₁ l₁ (facePt (L / 2) w) -
        affineFn a₂ l₂ (xN L y) * affineFn a₂ l₂ (facePt (L / 2) w)) *
      kerN (L / 2) (L / 2) 0 (xN L y) w| ≤ 2 * Real.pi * K := by
  set r' := min ρ (min (L / 2 - y.1) (L / 2 - w.1))
  have hr' : 0 < r' := lt_min hρ (lt_min (by linarith) (by linarith))
  have hr1 : r' ≤ ρ := min_le_left _ _
  have hr2 : r' ≤ L / 2 - y.1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r' ≤ L / 2 - w.1 := (min_le_right _ _).trans (min_le_right _ _)
  rw [Prod.dist_eq] at hyd hwd
  have hy1 : |y.1 - L / 2| < ρ := by
    have := (le_max_left _ _).trans_lt hyd; rwa [Real.dist_eq] at this
  have hy2 : |y.2 - z| < ρ := by
    have := (le_max_right _ _).trans_lt hyd; rwa [Real.dist_eq] at this
  have hw1 : |w.1 - L / 2| < ρ := by
    have := (le_max_left _ _).trans_lt hwd; rwa [Real.dist_eq] at this
  have hw2 : |w.2 - z| < ρ := by
    have := (le_max_right _ _).trans_lt hwd; rwa [Real.dist_eq] at this
  rw [abs_lt] at hy1 hy2 hw1 hw2
  have hball1 : ∀ c : ℝ, L / 2 - ρ < c → c + r' ≤ L / 2 → ball c r' ⊆ win1 L ρ := by
    intro c hc1 hc2 t ht
    rw [mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by linarith, by linarith⟩
  have hball2 : ∀ c : ℝ, |c - z| < ρ → ball c r' ⊆ win2 z ρ := by
    intro c hc t ht
    rw [mem_ball, Real.dist_eq, abs_lt] at ht
    rw [abs_lt] at hc
    exact ⟨by linarith, by linarith⟩
  have hF : ContinuousOn (Function.uncurry (edgeF L a₁ a₂ l₁ l₂)) (ball (y, w) r') := by
    refine (continuousOn_edgeF L a₁ a₂ l₁ l₂).mono fun q hq => ?_
    rw [mem_ball, Prod.dist_eq] at hq
    have := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hq)
    have h' : |q.2.1 - w.1| < r' := this
    rw [abs_lt] at h'
    change q.2.1 < L / 2
    linarith
  have hB := abs_le_of_product_bound (F := edgeF L a₁ a₂ l₁ l₂) (p := y) (q := w) (C := K) hr' hF
    (fun θ₁ θ₂ η₁ η₂ s1 s2 s3 s4 t1 t2 t3 t4 =>
      hK θ₁ θ₂ η₁ η₂ ⟨s1, s2, t1.trans (hball1 _ (by linarith) (by linarith)),
          t2.trans (hball2 _ (abs_lt.2 ⟨by linarith, by linarith⟩))⟩
        ⟨s3, s4, t3.trans (hball1 _ (by linarith) (by linarith)),
          t4.trans (hball2 _ (abs_lt.2 ⟨by linarith, by linarith⟩))⟩)
  have hpi : 0 < 2 * Real.pi := by positivity
  have : (affineFn a₁ l₁ (xN L y) * affineFn a₁ l₁ (facePt (L / 2) w) -
        affineFn a₂ l₂ (xN L y) * affineFn a₂ l₂ (facePt (L / 2) w)) *
      kerN (L / 2) (L / 2) 0 (xN L y) w = 2 * Real.pi * edgeF L a₁ a₂ l₁ l₂ y w := by
    unfold edgeF; field_simp
  rw [this, abs_mul, abs_of_pos hpi]
  exact mul_le_mul_of_nonneg_left hB hpi.le

end Two

/-! ## The theorem -/

section Main

theorem isBoxBdryPoint_of {L : ℝ} {x : R3} (h0 : |x 0| ≤ L / 2) (h1 : |x 1| ≤ L / 2)
    (h2 : |x 2| ≤ L / 2) (k : Fin 3) (hk : |x k| = L / 2) : IsBoxBdryPoint L x :=
  ⟨fun j => by fin_cases j <;> assumption, k, hk⟩

/-- **Adjacent-face Calderón uniqueness with an affine layer.** Let `γ₁, γ₂` be conductivities of
the a-priori class on the box `Q_L = [-L/2, L/2]³`: `C²`, `c ≤ γ ≤ C`, Hölder gradient, `√γ`
affine on `{R < ‖x‖} ∩ Q_L` (coefficients unknown and possibly different), Liouville potential
bounded with an `H^α` bound on the ball of radius `R`; the core `‖x‖ ≤ R` is arbitrary. Fix an edge
point `(L/2, L/2, z)` with `|z| < L/2` and `r > 0`. If the exact DtN data of `γ₁, γ₂` agree for all
smooth inputs living on the open patch `V_D` and all smooth outputs living on the open patch `V_N`,
where `V_D` contains the half-disc of radius `r` of the face `x₁ = L/2` at that edge point and
`V_N` the half-disc of radius `r` of the face `x₀ = L/2`, then `γ₁ = γ₂` on the closed box.
`V_D` and `V_N` may be disjoint. -/
theorem adjacent_face_calderon_unique {L R c C Λ M β N α S_H z r : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc : 0 < c) (hcC : c ≤ C) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hN0 : 0 ≤ N) (hα : 0 < α) (hz : |z| < L / 2) (hr : 0 < r)
    {V_D V_N : Set R3} (hVD : IsOpen V_D) (hVN : IsOpen V_N)
    (hD : ∀ x, IsBoxBdryPoint L x → x 1 = L / 2 → x 0 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_D)
    (hN : ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → x 1 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_N)
    {γ₁ γ₂ : R3 → ℝ}
    (hc₁ : AffineAprioriClass L R c C Λ M β N α S_H γ₁)
    (hc₂ : AffineAprioriClass L R c C Λ M β N α S_H γ₂)
    (hdata : LocalDtNClose hL hc (continuous_isoMat3 hc₁.contDiff.continuous)
      (isAnisoElliptic_isoMat3 hc₁.bnd) (continuous_isoMat3 hc₂.contDiff.continuous)
      (isAnisoElliptic_isoMat3 hc₂.bnd) V_D V_N 0) :
    ∀ x ∈ closedBox L, γ₁ x = γ₂ x := by
  have hR2 : R < L / 2 := by linarith
  set σ := (max R 0 + L / 2) / 2 with hσdef
  have hσR : R < σ := by have := le_max_left R 0; linarith
  have hσ0 : 0 < σ := by have := le_max_right R 0; linarith
  have hσL : σ < L / 2 := by have := max_lt hR2 (half_pos hL); linarith
  obtain ⟨a₁, l₁, h₁⟩ := hc₁.toAffineLayerClass.exists_affineLayer hL hc hσR hσL
  obtain ⟨a₂, l₂, h₂⟩ := hc₂.toAffineLayerClass.exists_affineLayer hL hc hσR hσL
  have hm : 0 < √c := Real.sqrt_pos.2 hc
  have hA : 0 < slopeConst L C := by
    unfold slopeConst
    exact mul_pos (Real.sqrt_pos.2 (hc.trans_le hcC)) (by positivity)
  set ρ := min (r / 5) ((L / 2 - |z|) / 9) with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) (by linarith)
  have hρz : 9 * ρ ≤ L / 2 - |z| := by
    have := min_le_right (r / 5) ((L / 2 - |z|) / 9); linarith
  have hr5 : 5 * ρ ≤ r := by have := min_le_left (r / 5) ((L / 2 - |z|) / 9); linarith
  obtain ⟨K, hK⟩ := exists_edgeF_product_bound hL hρ hρz hσ0 hσL hm hc hr5
    hc₁.contDiff.continuous hc₂.contDiff.continuous hc₁.bnd hc₂.bnd h₁ h₂ hD hN hdata
  obtain ⟨ha, hl⟩ := layers_eq_of_edge_bound hL hm hσL.le h₁ h₂ hρ (by linarith)
    (edge_kernel_bound hρ hK)
  have hz0 := abs_nonneg z
  have hρL : ρ ≤ L := by linarith
  have hb1 : |L / 2 - ρ| ≤ L / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hb2 : |L / 2| = L / 2 := abs_of_pos (half_pos hL)
  have hnear : ∀ x : R3, |x 0 - L / 2| < 2 * ρ → |x 1 - L / 2| < 2 * ρ → x 2 = z →
      (x 0 = L / 2 ∨ x 1 = L / 2) → ‖x - edgePt L z‖ < r := fun x h0 h1 h2 h3 =>
    (norm_sub_edgePt_lt hρ h0 h1 (by rw [h2, sub_self, abs_zero]; linarith) h3).trans_le hr5
  have hρ' : |L / 2 - ρ - L / 2| < 2 * ρ := by
    rw [show L / 2 - ρ - L / 2 = -ρ by ring, abs_neg, abs_of_pos hρ]; linarith
  have h0' : |L / 2 - L / 2| < 2 * ρ := by rw [sub_self, abs_zero]; linarith
  set pD := facePt (L / 2) (L / 2 - ρ, z)
  set pN := xN L (L / 2 - ρ, z)
  have hpD : IsBoxBdryPoint L pD :=
    isBoxBdryPoint_of (by simpa [pD] using hb1) (by simpa [pD] using hb2.le)
      (by simpa [pD] using hz.le) 1 (by simpa [pD] using hb2)
  have hpN : IsBoxBdryPoint L pN :=
    isBoxBdryPoint_of (by simpa [pN] using hb2.le) (by simpa [pN] using hb1)
      (by simpa [pN] using hz.le) 0 (by simpa [pN] using hb2)
  have hpDV : pD ∈ V_D := hD pD hpD (by simp [pD]) (by simp only [pD, facePt_zero]; linarith)
    (hnear pD (by simpa [pD] using hρ') (by simpa [pD] using h0') (by simp [pD])
      (Or.inr (by simp [pD])))
  have hpNV : pN ∈ V_N := hN pN hpN (by simp [pN]) (by simp only [pN, xN_one]; linarith)
    (hnear pN (by simpa [pN] using h0') (by simpa [pN] using hρ') (by simp [pN])
      (Or.inl (by simp [pN])))
  exact eq_of_layers_eq hL hRL hc hcC hΛ hM hβ hβ1 hN0 hα hm hA hσ0 hσL hVD hVN ⟨pD, hpDV, hpD⟩
    ⟨pN, hpNV, hpN⟩ hc₁ hc₂ h₁ h₂ ha hl hdata

/-- **Non-vacuity.** Every hypothesis of `adjacent_face_calderon_unique` is met, with disjoint
patches, by a conductivity that is not constant: `√γ = 4L + x₀` on the closed box (so `γ` varies by
the factor `(9/7)²` across it), `γ₁ = γ₂ = γ`, `V_D = {x₀ < x₁}`, `V_N = {x₁ < x₀}`, any edge
point `z` and any radius `r`. -/
theorem adjacent_face_calderon_unique_nonvacuous {L R : ℝ} (hL : 0 < L) (hRL : 2 * R < L) :
    ∃ γ : R3 → ℝ, AffineAprioriClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 0 1 0 γ ∧
      (∃ x ∈ closedBox L, ∃ y ∈ closedBox L, γ x ≠ γ y) ∧
      IsOpen {x : R3 | x 0 < x 1} ∧ IsOpen {x : R3 | x 1 < x 0} ∧
      Disjoint {x : R3 | x 0 < x 1} {x : R3 | x 1 < x 0} ∧
      (∀ z r : ℝ, ∀ x, IsBoxBdryPoint L x → x 1 = L / 2 → x 0 < L / 2 →
        ‖x - edgePt L z‖ < r → x ∈ {x : R3 | x 0 < x 1}) ∧
      (∀ z r : ℝ, ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → x 1 < L / 2 →
        ‖x - edgePt L z‖ < r → x ∈ {x : R3 | x 1 < x 0}) ∧
      ∀ (hc : AffineAprioriClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 0 1 0 γ),
        LocalDtNClose hL (pow_pos hL 2) (continuous_isoMat3 hc.contDiff.continuous)
          (isAnisoElliptic_isoMat3 hc.bnd) (continuous_isoMat3 hc.contDiff.continuous)
          (isAnisoElliptic_isoMat3 hc.bnd) {x : R3 | x 0 < x 1} {x : R3 | x 1 < x 0} 0 := by
  obtain ⟨γ, hγ, hsq⟩ := affineAprioriClass_witness (N := 0) (α := 1) (S_H := 0) (R := R) hL hRL
    le_rfl
  have h0 : Continuous fun x : R3 => x 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have h1 : Continuous fun x : R3 => x 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  refine ⟨γ, hγ, ?_, isOpen_lt h0 h1, isOpen_lt h1 h0, ?_,
    fun z r x _ hx1 hx0 _ => by change x 0 < x 1; rw [hx1]; exact hx0,
    fun z r x _ hx0 hx1 _ => by change x 1 < x 0; rw [hx0]; exact hx1,
    fun hc g h _ _ _ _ => by simp⟩
  · have hx : (0 : R3) ∈ closedBox L := fun j => by
      simp only [PiLp.zero_apply, abs_zero]; positivity
    set e : R3 := EuclideanSpace.single 0 (L / 2)
    have he : e ∈ closedBox L := fun j => by
      fin_cases j <;> simp [e, abs_of_pos (half_pos hL), (half_pos hL).le]
    refine ⟨0, hx, e, he, fun h => ?_⟩
    have e1 := hsq 0 hx
    have e2 := hsq e he
    rw [h] at e1
    rw [e1] at e2
    simp [e] at e2
    linarith
  · rw [Set.disjoint_left]
    intro x (hx : x 0 < x 1) (hy : x 1 < x 0)
    linarith

end Main

end MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D
