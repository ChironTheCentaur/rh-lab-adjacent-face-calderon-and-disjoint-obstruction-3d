/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AdjacentFaceCurrent3D
public import MathlibExt.Analysis.Scattering.FaceReflectionWeyl3D
public import MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D

/-!
# The local current formula on the output face (AH106a Theorem B, rung B2)

`γ = s²` with `s = a + l·x` affine in a layer next to `∂Q`, and `g` smooth with `g = 0` on the
face `F_N = {x₀ = L/2}`. Near every point `p` of the open face, `w = s u_g` (with `u_g` the weak
`γ`-harmonic lift of `g`) is harmonic and has zero trace on `F_N`, so the face Weyl lemma gives a
smooth harmonic `U` near `p`, vanishing on the plane, and Green's identity on the box turns the
DtN pairing against any test `H` supported near `p` into the face integral `∫ H s ∂₀U`.

* `localCurrent_of_layer`: rung B2, proving `AdjacentFaceCurrent3D.LocalCurrent` (the named
  input of rung B3) at every point of the open face.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D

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

variable {L z ρ : ℝ}

open MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D
open MathlibExt.Analysis.Scattering.FaceReflectionWeyl3D
open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D
open MathlibExt.Analysis.PDE.SchrodingerCarleman3D hiding E3
open MathlibExt.Analysis.PDE.CoordReflectWeyl
open MathlibExt.Analysis.Scattering.AdjacentFaceCurrent3D

section Geometry

variable {L ρ : ℝ} {p : R3}

theorem boxPoint_self (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) : boxPoint b3 j t y j = t := by
  rw [EdgeDtNKernel3D.boxPoint_coord]; simp

theorem abs_boxPoint_le {j : Fin 3} {t : ℝ} {y : Fin 2 → ℝ} (hy : y ∈ boxCube 2 L)
    (ht : |t| ≤ L / 2) (k : Fin 3) : |boxPoint b3 j t y k| ≤ L / 2 := by
  rw [EdgeDtNKernel3D.boxPoint_coord]
  refine Fin.succAboveCases j ?_ (fun i => ?_) k
  · simpa using ht
  · have hi := hy i (mem_univ i)
    simp only [Fin.insertNth_apply_succAbove]
    exact abs_le.2 ⟨by linarith [hi.1], hi.2⟩

/-- A boundary point in a face ball centred on `{x₀ = L/2}` lies on that face. -/
theorem faceBall_bdry_mem (hF : FaceBall L 0 p ρ) {j : Fin 3} {t : ℝ} {y : Fin 2 → ℝ}
    (ht : |t| = L / 2) (hx : boxPoint b3 j t y ∈ ball p ρ) : j = 0 ∧ t = L / 2 := by
  by_cases hj : j = 0
  · subst hj
    refine ⟨rfl, ?_⟩
    have h1 := hF.lower_lt hx
    rw [boxPoint_self] at h1
    rcases abs_eq (by linarith [abs_nonneg t] : 0 ≤ L / 2) |>.1 ht with h | h
    · exact h
    · exfalso; rw [h] at h1; linarith
  · have h1 := hF.coord_lt hx hj
    rw [boxPoint_self] at h1
    exact absurd ht h1.ne

theorem faceBall_eq_zero_of_bdry (hF : FaceBall L 0 p ρ) {f : R3 → ℝ}
    (hf : tsupport f ⊆ ball p ρ) {j : Fin 3} {t : ℝ} {y : Fin 2 → ℝ} (ht : |t| = L / 2)
    (hjt : j ≠ 0 ∨ t ≠ L / 2) : f (boxPoint b3 j t y) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hx => ?_
  obtain ⟨h1, h2⟩ := faceBall_bdry_mem hF ht (hf hx)
  rcases hjt with h | h
  · exact h h1
  · exact h h2

/-- A function supported in the face ball and vanishing on the face vanishes on `∂Q`. -/
theorem faceBall_vanishes (hF : FaceBall L 0 p ρ) (hL : 0 < L) {f : R3 → ℝ}
    (hf : tsupport f ⊆ ball p ρ)
    (hface : ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → f x = 0) : VanishesBoxBdryR L f := by
  have hL2 : |L / 2| = L / 2 := abs_of_pos (by linarith)
  have hL2' : |-L / 2| = L / 2 := by rw [neg_div, abs_neg, hL2]
  intro j y hy
  refine ⟨?_, faceBall_eq_zero_of_bdry hF hf hL2' (Or.inr (by linarith))⟩
  by_cases hj : j = 0
  · subst hj
    refine hface _ ⟨abs_boxPoint_le hy hL2.le, 0, ?_⟩ (boxPoint_self 0 _ y)
    rw [boxPoint_self, hL2]
  · exact faceBall_eq_zero_of_bdry hF hf hL2 (Or.inl hj)

end Geometry

section Congr

variable {L : ℝ}

/-- The plain energy against a test supported in a set only sees the gradient there. -/
theorem bilin_one_congr (hL : 0 < L) {w w' : H1Box3 L} {S : Set R3}
    (hjet : ∀ᵐ x ∂(μBox3 L), x ∈ S → ∀ j : Fin 3, h1c w' j.succ x = h1c w j.succ x)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ S) :
    h1AnisoBilin L (fun _ => 1) w' (embH1 L hL φ hφ) =
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ hφ) := by
  rw [h1AnisoBilin_one_eq, h1AnisoBilin_one_eq]
  refine integral_congr_ae ?_
  filter_upwards [hjet, h1c_embH1_ae hL hφ] with x hx h2
  by_cases hxS : x ∈ S
  · simp only [hx hxS]
  · have hz : ∀ j : Fin 3, h1c (embH1 L hL φ hφ) j.succ x = 0 := fun j => by
      rw [h2.2 j]
      exact CoreEnergyDuality3D.gradVec_eq_zero_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h => hxS (hsupp h)) j
    simp only [hz, mul_zero]

end Congr

section Main

variable {L σ m A c C : ℝ} {γ s : R3 → ℝ} {a : ℝ} {l : Fin 3 → ℝ}

theorem affineFn_eq_affineFun (a : ℝ) (l : Fin 3 → ℝ) : affineFn a l = affineFun a l := rfl

/-- **Rung B2: the local current formula.** -/
theorem localCurrent_of_layer (hL : 0 < L) (hc : 0 < c) (hm : 0 < m)
    (h : AffineLayer L σ m A γ s a l) (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C)
    {g : R3 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → g x = 0)
    {p : R3} (hp : p ∈ facePiece 0 (L / 2) (L / 2)) (hσL : σ < L / 2) :
    ∃ r > 0, LocalCurrent hL hc hγ hb a l g hg p r := by
  -- the radius
  have hp1 : |p 1| < L / 2 := abs_lt.2 (hp.2 1 (by decide))
  have hp2 : |p 2| < L / 2 := abs_lt.2 (hp.2 2 (by decide))
  set d := min L (min (L / 2 - σ) (min (L / 2 - |p 1|) (L / 2 - |p 2|))) with hd
  have hd0 : 0 < d := lt_min hL (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hdL : d ≤ L := min_le_left _ _
  have hdσ : d ≤ L / 2 - σ := (min_le_right _ _).trans (min_le_left _ _)
  have hd1 : d ≤ L / 2 - |p 1| :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd2 : d ≤ L / 2 - |p 2| :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set r := d / 8 with hr
  have hr0 : 0 < r := by positivity
  have hF : ∀ ρ, 0 < ρ → ρ ≤ 4 * r → FaceBall L 0 p ρ := fun ρ hρ hρr => by
    refine ⟨hρ, hp.1, by linarith, fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · simp only [Fin.mk_one, Fin.isValue]; linarith
    · simp only [Fin.reduceFinMk, Fin.isValue]; linarith
  have hF4 := hF (4 * r) (by positivity) le_rfl
  -- the ball `B(p, 2r)` lies in the layer
  have hlay : ∀ x ∈ ball p (2 * r), σ < supNorm3 x := fun x hx => by
    have h1 := abs_sub_lt_of_mem_ball' hx 0
    rw [hp.1, abs_lt] at h1
    have : x 0 ≤ supNorm3 x := (le_abs_self _).trans (le_max_left _ _)
    linarith
  have hcore : ∀ {f : R3 → ℝ}, tsupport f ⊆ ball p (2 * r) → ∀ x, supNorm3 x < σ → f x = 0 :=
    fun {f} hf x hx => image_eq_zero_of_notMem_tsupport fun h' => by
      linarith [hlay x (hf h')]
  -- the lift and `w = s u`
  set G := embH1 L hL g (contDiff_one_of_top hg) with hG
  set u := weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) G
    with hu
  set w := h1MulSmooth L h.contDiff u with hw
  -- the cut-off and the `H¹₀` element `w'`
  let bump : ContDiffBump p := ⟨3 * r, 7 * r / 2, by positivity, by linarith⟩
  have hχ : ContDiff ℝ 2 (⇑bump) := bump.contDiff
  have hζ : ContDiff ℝ 2 (fun x => bump x * s x) := hχ.mul h.contDiff
  have he : ContDiff ℝ 2 (fun x => (bump x * s x) * g x) := hζ.mul (hg.of_le (by simp))
  have hsuppχ : tsupport (⇑bump) ⊆ ball p (4 * r) := by
    rw [bump.tsupport_eq]
    exact closedBall_subset_ball (by change 7 * r / 2 < 4 * r; linarith)
  have he_supp : tsupport (fun x => (bump x * s x) * g x) ⊆ ball p (4 * r) :=
    (tsupport_mul_subset_left.trans tsupport_mul_subset_left).trans hsuppχ
  have he_van : VanishesBoxBdryR L (fun x => (bump x * s x) * g x) :=
    faceBall_vanishes hF4 hL he_supp fun x hx hx0 => by simp [hg0 x hx hx0]
  set w' := h1MulSmooth L hζ (u - G) + embH1 L hL (fun x => (bump x * s x) * g x)
    (he.of_le (by norm_num)) with hw'
  have hw'0 : w' ∈ H10Box3 L hL :=
    (H10Box3 L hL).add_mem (h1MulSmooth_mem_H10 hL hζ
      (weakAnisoDirichletLift_sub_mem hL hc _ _ G)) (embH1_mem_H10Box3 hL he he_van)
  -- `w'` and `w` have the same jets on `B(p, 3r)`
  have hjet : ∀ᵐ x ∂(μBox3 L), x ∈ ball p (3 * r) →
      h1c w' 0 x = h1c w 0 x ∧ ∀ j : Fin 3, h1c w' j.succ x = h1c w j.succ x := by
    filter_upwards [h1c_add_ae (h1MulSmooth L hζ (u - G)) (embH1 L hL _ (he.of_le (by norm_num))),
      h1c_h1MulSmooth_ae L hζ (u - G), h1c_sub_ae L u G, h1c_embH1_ae hL (contDiff_one_of_top hg),
      h1c_embH1_ae hL (he.of_le (by norm_num)), h1c_h1MulSmooth_ae L h.contDiff u]
      with x hadd hmul hsub hGx hex hwx hx
    have hev : (⇑bump) =ᶠ[𝓝 x] fun _ => 1 :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun y hy =>
        bump.one_of_mem_closedBall (ball_subset_closedBall hy)
    have hb1 : bump x = 1 := hev.self_of_nhds
    have hevζ : (fun y => bump y * s y) =ᶠ[𝓝 x] s :=
      hev.mono fun y hy => by simp only at hy ⊢; rw [hy, one_mul]
    have heve : (fun y => (bump y * s y) * g y) =ᶠ[𝓝 x] fun y => s y * g y :=
      hev.mono fun y hy => by simp only at hy ⊢; rw [hy, one_mul]
    have hgζ : ∀ j, gradVec (fun y => bump y * s y) x j = gradVec s x j := fun j => by
      unfold gradVec; rw [hevζ.fderiv_eq]
    have hge : ∀ j, gradVec (fun y => (bump y * s y) * g y) x j =
        s x * gradVec g x j + g x * gradVec s x j := fun j => by
      have : gradVec (fun y => (bump y * s y) * g y) x j = gradVec (fun y => s y * g y) x j := by
        unfold gradVec; rw [heve.fderiv_eq]
      rw [this, gradVec_mul (h.contDiff.differentiable (by norm_num))
        (hg.differentiable (by simp))]
    refine ⟨?_, fun j => ?_⟩
    · rw [hadd 0, hmul.1, hsub 0, hGx.1, hex.1, hwx.1, hb1]; ring
    · rw [hadd j.succ, hmul.2 j, hsub 0, hsub j.succ, hGx.1, hGx.2 j, hex.2 j, hge j, hgζ j,
        hwx.2 j, hb1]
      ring
  have hjet' : ∀ᵐ x ∂(μBox3 L), x ∈ ball p (3 * r) →
      ∀ j : Fin 3, h1c w' j.succ x = h1c w j.succ x :=
    hjet.mono fun x hx hxb => (hx hxb).2
  -- `w` is weakly harmonic against tests in the layer that vanish on `∂Q`
  have hharm : ∀ ψ : R3 → ℝ, ∀ hψ : ContDiff ℝ ∞ ψ, tsupport ψ ⊆ ball p (2 * r) →
      VanishesBoxBdryR L ψ →
        h1AnisoBilin L (fun _ => 1) w' (embH1 L hL ψ (contDiff_one_of_top hψ)) = 0 := by
    intro ψ hψ hψs hψb
    rw [bilin_one_congr hL hjet' (contDiff_one_of_top hψ)
      (hψs.trans (ball_subset_ball (by linarith)))]
    have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
    have hlayer := CoreEnergyDuality3D.layerSupported_embH1 hL (contDiff_one_of_top hψ)
      (hcore hψs)
    rw [bilin_mul_lift hL hc hm h hγ hb G hlayer]
    have h0 : embH1 L hL ψ (contDiff_one_of_top hψ) ∈ H10Box3 L hL := embH1_mem_H10Box3 hL hψ2 hψb
    rw [Finset.sum_eq_zero fun j _ => by rw [bdryForm_eq_zero hL j G h0, mul_zero], add_zero]
    exact weakAnisoDirichletLift_harmonic hL hc _ _ G _ (h1MulSmooth_mem_H10 hL _ h0)
  -- the smooth harmonic representative
  obtain ⟨U, hU, hΔU, hUae⟩ := exists_smooth_harmonic_rep_face_ball hL hw'0
    (hF (2 * r) (by positivity) (by linarith)) hharm
  have hr2 : 2 * r / 2 = r := by ring
  rw [hr2] at hΔU hUae
  have hU0 : ∀ x ∈ ball p r, x 0 = L / 2 → U x = 0 :=
    eq_zero_on_plane_of_ae_oddRefl hU.continuous hp.1 hUae
  refine ⟨r, hr0, U, hU, hΔU, hU0, fun H hH hHs => ?_⟩
  have hH1 : ContDiff ℝ 1 H := contDiff_one_of_top hH
  set Ft : R3 → ℝ := fun x => affineFn a l x * H x with hFtdef
  have hFt : ContDiff ℝ ∞ Ft := (contDiff_affineFun a l).mul hH
  have hFt2 : ContDiff ℝ 2 Ft := hFt.of_le (by simp)
  have hU2 : ContDiff ℝ 2 U := hU.of_le (by simp)
  have hFts : tsupport Ft ⊆ ball p r := tsupport_mul_subset_right.trans hHs
  have hFts2 : tsupport Ft ⊆ ball p (2 * r) := hFts.trans (ball_subset_ball (by linarith))
  have hFts3 : tsupport Ft ⊆ ball p (3 * r) := hFts.trans (ball_subset_ball (by linarith))
  have hHs2 : tsupport H ⊆ ball p (2 * r) := hHs.trans (ball_subset_ball (by linarith))
  have hFtc : HasCompactSupport Ft :=
    (isCompact_closedBall p r).of_isClosed_subset (isClosed_tsupport _)
      (hFts.trans ball_subset_closedBall)
  -- step a: the pairing is the plain energy of `w` against `s H`
  have hlayF := CoreEnergyDuality3D.layerSupported_embH1 hL (contDiff_one_of_top hFt)
    (hcore hFts2)
  have hinv : h1MulSmooth L (h.inv_contDiff hm) (embH1 L hL Ft (contDiff_one_of_top hFt)) =
      embH1 L hL H hH1 := by
    have e1 := CoreEnergyDuality3D.h1MulSmooth_embH1_layer hL h hH1 (hcore hHs2)
    have e2 : embH1 L hL Ft (contDiff_one_of_top hFt) =
        h1MulSmooth L h.contDiff (embH1 L hL H hH1) := by rw [e1]; rfl
    rw [e2]
    exact CoreEnergyDuality3D.h1MulSmooth_inv_mul h.contDiff (h.ne_zero hm) _
  have hbd : ∀ j, bdryForm j G (embH1 L hL Ft (contDiff_one_of_top hFt)) = 0 := fun j => by
    have hgF : ContDiff ℝ 2 (fun x => g x * Ft x) := (hg.mul hFt).of_le (by simp)
    have hgFv : VanishesBoxBdryR L (fun x => g x * Ft x) :=
      faceBall_vanishes hF4 hL (tsupport_mul_subset_right.trans
        (hFts.trans (ball_subset_ball (by linarith)))) fun x hx hx0 => by simp [hg0 x hx hx0]
    have h1 := integral_weakGrad_eq_zero (embH1 L hL (fun _ => (1 : ℝ)) contDiff_const) hgF hgFv j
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
  -- step d: on the box side of the ball `U` is `w'`
  have hstepD : ∫ x in boxSetND b3 L, val0 w' x * Δ Ft x = ∫ x in boxSetND b3 L, U x * Δ Ft x := by
    refine integral_congr_ae ?_
    have hae1 := (ae_restrict_iff' measurableSet_ball).1 hUae
    filter_upwards [ae_restrict_of_ae hae1, ae_supNorm3_lt L] with x hx hxL
    by_cases hxt : x ∈ tsupport Ft
    · have hxr := hFts hxt
      have hx0 : x 0 < L / 2 := lt_of_le_of_lt ((le_abs_self _).trans (le_max_left _ _)) hxL
      rw [hx hxr, oddRefl_def, indicator_of_mem (show x ∈ lowerHalf 0 (L / 2) from hx0.le),
        indicator_of_notMem (fun h' => by have := coordReflect_mem_lowerHalf_iff.1 h'; linarith),
        sub_zero]
    · rw [laplacian_eq_zero_of_notMem_tsupport hxt, mul_zero, mul_zero]
  -- step e: Green's identity on the box, twice
  have hL2 : |L / 2| = L / 2 := abs_of_pos (by linarith)
  have hL2' : |-L / 2| = L / 2 := by rw [neg_div, abs_neg, hL2]
  have hFr := hF r hr0 (by linarith)
  have hi : ∀ {f : R3 → ℝ}, Continuous f → IntegrableOn f (boxSetND b3 L) := fun hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have g1 := box_greens_first_identity_R3 hL hFt2 hU2
  have g2 := box_greens_first_identity_R3 hL hU2 hFt2
  have hz1 : ∀ x, Ft x * (∑ j : Fin 3, gradVec (fun z => gradVec U z j) x j) = 0 := fun x => by
    by_cases hx : x ∈ ball p r
    · have : (∑ j : Fin 3, gradVec (fun z => gradVec U z j) x j) = 0 := by
        rw [show (∑ j : Fin 3, gradVec (fun z => gradVec U z j) x j) = lapR U x from rfl,
          lapR_eq_laplacian hU2, hΔU x hx]
      rw [this, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hFts h')), zero_mul]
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
        rw [faceBall_eq_zero_of_bdry hFr hFts hL2' (Or.inr (by linarith)), zero_mul, sub_zero]
      · refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
        simp only [Pi.zero_apply]
        rw [faceBall_eq_zero_of_bdry hFr hFts hL2 (Or.inl hj),
          faceBall_eq_zero_of_bdry hFr hFts hL2' (Or.inl hj)]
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
      · have hxb := hFts hx
        obtain ⟨hj, htt⟩ := faceBall_bdry_mem hFr ht hxb
        subst hj
        rw [hU0 _ hxb (by rw [boxPoint_self, htt]), zero_mul]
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
  rw [hstepA, ← bilin_one_congr hL hjet' (contDiff_one_of_top hFt) hFts3,
    show h1AnisoBilin L (fun _ => 1) w' (embH1 L hL Ft (contDiff_one_of_top hFt)) =
      -∫ x in boxSetND b3 L, val0 w' x * Δ Ft x by
        rw [integral_box_mul_laplacian_eq_neg_bilin hL hw'0 hFt hFtc, neg_neg],
    hstepD, e2, neg_neg, e1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hpd : ∀ x, pd U 0 x = gradVec U x 0 := fun x => rfl
  simp only [hFtdef, hpd]
  ring

end Main

end MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D
