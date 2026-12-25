/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SeparatePatchEdgeTests3D
public import MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D

/-!
# The edge gap for one scale: a priori and small-data bounds (SS4e, part 2 assembly)

Rung SS4e of the separate-patch stability plan (`ah106a-adjface/sep-stab/ss4/S4E_PLAN.md`).
For the edge tests of `EdgeGapLe` with explicit bumps (output bumps at `c₁, c₂`, input bumps at
`d₁, d₂`, radius `r`), the pairing gap of two affine layers equals, after the swap of the first
two coordinates and thinning, the face integral of the swapped current difference `D` of
`exists_edge_diff` against the thinned swapped output (`∫ = 1`). Hence

* always: gap `≤ edgeKD L A β G₀`;
* if SS3 gives the bound `K` and `K` is small: S4d gives `∫_{ball} D² ≤ δ = s4C … K^{s4θ u}`, and
  the cone chain (`abs_le_at_edge`) gives gap `≤ edgeBound (β/2) (coneM KD (u/16)) δ N u`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapCore3D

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


open MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D
open MathlibExt.Analysis.Scattering.FaceReflectionWeyl3D
open MathlibExt.Analysis.PDE.CoordReflectWeyl
open MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D
open MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D

local notation "pdN" => MathlibExt.Analysis.PDE.SchrodingerCarleman3D.pd
open MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D
open MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D
open MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D
open MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D
open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D
open MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D
open MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D
open MathlibExt.Analysis.Scattering.AdjacentFaceSwap3D
open MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D (swap01_apply swap01_swap01)
open MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D (nearN)
open MathlibExt.Analysis.Scattering.SeparatePatchEdgeTests3D
open MathlibExt.Analysis.Scattering.SeparatePatchFaceBall3D

theorem edgeIn_subset_edgeN {L R₀ β : ℝ} (hβ : 0 < β) : edgeIn L R₀ β ⊆ edgeN L R₀ β β := by
  rintro x ⟨h0, h1, h2, h3⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem bumpTest_ne_zero_imp {r y t : ℝ} (hr : 0 < r) (h : bumpTest r y t ≠ 0) : |t - y| < r := by
  by_contra hn
  exact h (SlabFacePairing3D.bumpTest_eq_zero hr (not_lt.1 hn))

/-- `|∫_face F D| ≤ B ∫_face |F|` when `|D| ≤ B` wherever `F ≠ 0` on the face. -/
theorem abs_face_integral_le {L B : ℝ} {F D : R3 → ℝ} (hF : Continuous F)
    (hB : ∀ y : Fin 2 → ℝ, F (boxPoint b3 0 (L / 2) y) ≠ 0 →
      |D (boxPoint b3 0 (L / 2) y)| ≤ B) :
    |∫ y in boxCube 2 L, F (boxPoint b3 0 (L / 2) y) * D (boxPoint b3 0 (L / 2) y)| ≤
      B * ∫ y in boxCube 2 L, |F (boxPoint b3 0 (L / 2) y)| := by
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((SeparatePatchFaceContinuation3D.integrableOn_boxCube_face hF.abs).const_mul B)
    (ae_of_all _ fun y => ?_)
  change |F _ * D _| ≤ B * |F _|
  rw [abs_mul]
  by_cases h : F (boxPoint b3 0 (L / 2) y) = 0
  · rw [h, abs_zero, zero_mul, mul_zero]
  · rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hB y h) (abs_nonneg _)

theorem bp_coord (L : ℝ) (y : Fin 2 → ℝ) :
    boxPoint b3 0 (L / 2) y 0 = L / 2 ∧ boxPoint b3 0 (L / 2) y 1 = y 0 ∧
      boxPoint b3 0 (L / 2) y 2 = y 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [boxPoint_b3_coord] <;> simp [Fin.insertNth_zero']
  rfl

/-- The swapped data point `(L/2, q₀, q₂)`. -/
def qSw (L q0 q2 : ℝ) : R3 := WithLp.toLp 2 ![L / 2, q0, q2]

set_option maxHeartbeats 1600000 in
-- one long assembly of S4b-S4d and the cone chain
/-- **The edge gap at one scale.** -/
theorem edge_gap_core {L c C σ m A u β r w K q0 q2 c₁ c₂ d₁ d₂ Bf Bf' : ℝ} {V_D : Set R3}
    {γ₁ γ₂ s₁ s₂ : R3 → ℝ} {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
    (hL : 0 < L) (hc : 0 < c) (hm : 0 < m) (hcC : c ≤ C)
    (h₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁) (h₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂)
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
    (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
    (hσ0 : 0 < σ) (hσL : σ < L / 2) (hβ : 0 < β) (hβL : β ≤ L) (hr : 0 < r) (hu : 0 < u)
    (huL : u ≤ L) (hw : w = (L / 2 - σ) / 8) (hβu : β ≤ u / 8)
    (huw : u < (L / 2 - σ) / 4 - β / 2)
    (hq0lo : -L / 2 + 3 * β / 2 + u ≤ q0) (hq0hi : q0 + u ≤ L / 2 - 7 * β / 2)
    (hq2 : |q2| + u ≤ L / 2 - 3 * β / 2) (hq0' : |q0| + 2 * u < L / 2)
    (hq2' : |q2| + 2 * u < L / 2) (hPσ : q0 + u ≤ σ)
    (hc₁ : |c₁| + r < L / 2) (hc₂ : |c₂| + r < L / 2)
    (hd₁ : -L / 2 + 3 * β / 2 + u / 8 ≤ d₁ - r) (hd₁' : d₁ + r + β / 2 ≤ L / 2 - 7 * β / 2)
    (hd₂ : |d₂| + r + u / 20 < L / 2 - 3 * β / 2)
    (hPV : ∀ (y₀ : ℝ × ℝ) (r' : ℝ), 0 < r' → r' ≤ u / 8 → |y₀.1 - q0| ≤ u / 2 →
      |y₀.2 - q2| ≤ u / 2 → VanishesOffPatch L V_D (patchTest L 0 y₀ r' ∘ swap01))
    (hSS3 : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ ∞ g), VanishesOffPatch L V_D g →
      (∀ x, IsBoxBdryPoint L x → σ < x 0 → g x = 0) →
      ∀ (G : R3 → ℝ) (hG : ContDiff ℝ ∞ G), tsupport G ⊆ nearN L σ →
        |weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
            (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL G (contDiff_one_of_top hG)) -
          weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
            (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL G (contDiff_one_of_top hG))| ≤
          K * boxNorm L (embH1 L hL g (contDiff_one_of_top hg)) *
            ∫ y in boxCube 2 L, |G (boxPoint b3 0 (L / 2) y)|)
    (hK : 0 ≤ K)
    (hBf : boxNorm L (embH1 L hL (sepTest (chiN L σ) (bumpTest r c₁) (bumpTest r c₂) ∘
      (faceIso 0 true).symm) (contDiff_one_of_top (contDiff_comp_faceIso_symm 0 true
        (contDiff_sepTest (contDiff_chiN L σ) ((contDiff_bumpTest r c₁).of_le (by simp))
          ((contDiff_bumpTest r c₂).of_le (by simp)))))) ≤ Bf)
    (hBf' : ‖h1ValLp L (embH1 L hL (sepTest (thinP L β) (bumpTest r c₁) (bumpTest r c₂) ∘
      (faceIso 1 true).symm) (contDiff_one_of_top (contDiff_comp_faceIso_symm 1 true
        (contDiff_sepTest (contDiff_thinP L β) ((contDiff_bumpTest r c₁).of_le (by simp))
          ((contDiff_bumpTest r c₂).of_le (by simp))))))‖ ≤ Bf') :
    let gIn := sepTest (chiN L σ) (bumpTest r d₁) (bumpTest r d₂) ∘ (faceIso 1 true).symm
    let hOut := sepTest (chiN L σ) (bumpTest r c₁) (bumpTest r c₂) ∘ (faceIso 0 true).symm
    let hgIn : ContDiff ℝ ∞ gIn := contDiff_comp_faceIso_symm 1 true
      (contDiff_sepTest (contDiff_chiN L σ) ((contDiff_bumpTest r d₁).of_le (by simp))
        ((contDiff_bumpTest r d₂).of_le (by simp)))
    let hhOut : ContDiff ℝ ∞ hOut := contDiff_comp_faceIso_symm 0 true
      (contDiff_sepTest (contDiff_chiN L σ) ((contDiff_bumpTest r c₁).of_le (by simp))
        ((contDiff_bumpTest r c₂).of_le (by simp)))
    let X := |weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (embH1 L hL gIn (contDiff_one_of_top hgIn)) (embH1 L hL hOut (contDiff_one_of_top hhOut)) -
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
        (embH1 L hL gIn (contDiff_one_of_top hgIn)) (embH1 L hL hOut (contDiff_one_of_top hhOut))|
    let KD := edgeKD L A β (SeparatePatchFaceContinuation3D.liftValConst L c C * Bf + Bf')
    X ≤ KD ∧ (0 < K → K ≤ s4Small L 0 u → s4C L 0 u KD * K ^ s4θ u ≤ coneM KD (u / 16) →
      X ≤ edgeBound (β / 2) (coneM KD (u / 16)) (s4C L 0 u KD * K ^ s4θ u) (edgeSteps L u) u) := by
  intro gIn hOut hgIn hhOut X KD
  have hL0 : (0 : ℝ) ≤ L := hL.le
  have hC0 : 0 < C := hc.trans_le hcC
  have hw0 : 0 < w := by rw [hw]; linarith
  have hwL : w ≤ L := by rw [hw]; linarith
  have hw4 : w < (L / 2 - σ) / 4 := by rw [hw]; linarith
  have hab : ∀ {t d ρ : ℝ}, |t - d| < ρ → |t| < |d| + ρ := fun h =>
    by have := abs_sub_abs_le_abs_sub _ _ |>.trans_lt h; linarith
  have hab' : ∀ {t d ρ : ℝ}, |t - d| ≤ ρ → |t| ≤ |d| + ρ := fun h =>
    by have := abs_sub_abs_le_abs_sub _ _ |>.trans h; linarith
  have hd₁b : |d₁| + r ≤ L / 2 := by
    have : |d₁| ≤ L / 2 - r := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hd₂b : |d₂| + r ≤ L / 2 := by linarith
  have hbc₁ := bumpTest_edges hr hc₁.le
  have hbc₂ := bumpTest_edges hr hc₂.le
  have hbd₁ := bumpTest_edges hr hd₁b
  have hbd₂ := bumpTest_edges hr hd₂b
  have hB : ∀ (r' y' : ℝ), ContDiff ℝ ∞ (bumpTest r' y') := fun r' y' =>
    (contDiff_bumpTest r' y').of_le (by simp)
  -- swapped conductivities
  have hγ₁' : Continuous (γ₁ ∘ faceIso 1 true) := hγ₁.comp (faceIso 1 true).continuous
  have hγ₂' : Continuous (γ₂ ∘ faceIso 1 true) := hγ₂.comp (faceIso 1 true).continuous
  have hb₁' : ∀ x, c ≤ (γ₁ ∘ faceIso 1 true) x ∧ (γ₁ ∘ faceIso 1 true) x ≤ C :=
    fun x => hb₁ (faceIso 1 true x)
  have hb₂' : ∀ x, c ≤ (γ₂ ∘ faceIso 1 true) x ∧ (γ₂ ∘ faceIso 1 true) x ≤ C :=
    fun x => hb₂ (faceIso 1 true x)
  -- the functions of the swapped world
  set f := sepTest (chiN L σ) (bumpTest r c₁) (bumpTest r c₂) ∘ (faceIso 1 true).symm with hfdef
  set f' := sepTest (thinP L β) (bumpTest r c₁) (bumpTest r c₂) ∘ (faceIso 1 true).symm
    with hf'def
  set G := sepTest (chiN L σ) (bumpTest r d₁) (bumpTest r d₂) ∘ (faceIso 0 true).symm with hGdef
  set G' := sepTest (thinP L w) (bumpTest r d₁) (bumpTest r d₂) ∘ (faceIso 0 true).symm
    with hG'def
  have hf : ContDiff ℝ ∞ f := contDiff_comp_faceIso_symm 1 true
    (contDiff_sepTest (contDiff_chiN L σ) (hB r c₁) (hB r c₂))
  have hf' : ContDiff ℝ ∞ f' := contDiff_comp_faceIso_symm 1 true
    (contDiff_sepTest (contDiff_thinP L β) (hB r c₁) (hB r c₂))
  have hGc : ContDiff ℝ ∞ G := contDiff_comp_faceIso_symm 0 true
    (contDiff_sepTest (contDiff_chiN L σ) (hB r d₁) (hB r d₂))
  have hG'c : ContDiff ℝ ∞ G' := contDiff_comp_faceIso_symm 0 true
    (contDiff_sepTest (contDiff_thinP L w) (hB r d₁) (hB r d₂))
  have hff' : ∀ x, IsBoxBdryPoint L x → f x = f' x :=
    sepIn_bdry_congr hL0 (by rw [chiN_half hσL, thinP_half hβ])
      (by rw [chiN_zero hσL (by linarith), thinP_neg hβ hβL]) hbc₁ hbc₂
  have hf'0 : ∀ x : R3, x 1 ≤ L / 2 - β → f' x = 0 := fun x hx => by
    rw [hf'def, sepIn_apply, thinP_eq_zero hβ hx, zero_mul, zero_mul]
  have hGG' : ∀ x, IsBoxBdryPoint L x → G x = G' x :=
    sepOut_bdry_congr hL0 (by rw [chiN_half hσL, thinP_half hw0])
      (by rw [chiN_zero hσL (by linarith), thinP_neg hw0 hwL]) hbd₁ hbd₂
  -- norms
  have bnCongr : ∀ (g₁ g₂ : R3 → ℝ) (h₁ : ContDiff ℝ 1 g₁) (h₂ : ContDiff ℝ 1 g₂), g₁ = g₂ →
      boxNorm L (embH1 L hL g₁ h₁) = boxNorm L (embH1 L hL g₂ h₂) := by
    rintro _ _ _ _ rfl; rfl
  have hfn : boxNorm L (embH1 L hL f (contDiff_one_of_top hf)) ≤ Bf :=
    ((bnCongr _ _ _ _ (sepOut_comp_swap01 _ _ _).symm).trans
      (boxNorm_comp_swap01 hL (contDiff_one_of_top hhOut))).trans_le hBf
  have hLV : 0 ≤ SeparatePatchFaceContinuation3D.liftValConst L c C := by
    unfold SeparatePatchFaceContinuation3D.liftValConst; positivity
  have hG : ∀ {γ : R3 → ℝ} (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C),
      ‖h1ValLp L (weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
        (embH1 L hL f (contDiff_one_of_top hf)) - embH1 L hL f' (contDiff_one_of_top hf'))‖ ≤
        SeparatePatchFaceContinuation3D.liftValConst L c C * Bf + Bf' := by
    intro γ hγ hb
    rw [map_sub]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hBf')
    exact (SeparatePatchFaceContinuation3D.lift_val_le hL hc hcC _ _ _).trans
      (mul_le_mul_of_nonneg_left hfn hLV)
  obtain ⟨D, hD, hΔ, hpd, hbd, hcur⟩ := exists_edge_diff (L := L) (γ₁ := γ₁ ∘ faceIso 1 true)
    (γ₂ := γ₂ ∘ faceIso 1 true) hL hc hm (affineLayer_swap01 h₁) (affineLayer_swap01 h₂)
    hγ₁' hγ₂' hb₁' hb₂' (R₀ := σ) le_rfl hσ0.le hσL hβ hf hf' hff' hf'0 (hG hγ₁' hb₁')
    (hG hγ₂' hb₂')
  -- the gap is the face integral of `G' D`
  have chain : ∀ {γ : R3 → ℝ} (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C),
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
          (embH1 L hL gIn (contDiff_one_of_top hgIn))
          (embH1 L hL hOut (contDiff_one_of_top hhOut)) =
        weakAnisoDtNPairing hL hc (continuous_isoMat3 (hγ.comp (faceIso 1 true).continuous))
          (isAnisoElliptic_isoMat3 (γ := γ ∘ faceIso 1 true) fun x => hb (faceIso 1 true x))
          (embH1 L hL f (contDiff_one_of_top hf)) (embH1 L hL G' (contDiff_one_of_top hG'c)) := by
    intro γ hγ hb
    have c1 := weakAnisoDtNPairing_congr_bdry hL hc
      (continuous_isoMat3 (hγ.comp (faceIso 1 true).continuous))
      (isAnisoElliptic_isoMat3 (γ := γ ∘ faceIso 1 true) fun x => hb (faceIso 1 true x))
      (hf.of_le (by simp)) (hf.of_le (by simp)) (hGc.of_le (by simp)) (hG'c.of_le (by simp))
      (fun _ _ => rfl) hGG'
    have c2 := pairing_swap01_of_eq hL hc hγ hb (contDiff_one_of_top hhOut)
      (contDiff_one_of_top hgIn) (contDiff_one_of_top hf) (contDiff_one_of_top hGc)
      (sepOut_comp_swap01 _ _ _).symm (sepIn_comp_swap01 _ _ _).symm
    rw [weakAnisoDtNPairing_symm, ← c2]
    exact c1
  have hG'E : tsupport G' ⊆ edgeN L σ β β := by
    refine (tsupport_sepOut_subset (tsupport_thinP hw0)
      (SeparatePatchEdgeTests3D.tsupport_bumpTest_subset hr)
      (SeparatePatchEdgeTests3D.tsupport_bumpTest_subset hr)).trans ?_
    rintro x ⟨h0, h1, h2⟩
    rw [edgeN_eq_edgeBox]
    have := le_abs_self d₂
    have := neg_abs_le d₂
    exact ⟨abs_lt.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩, by linarith [h1.1],
      by linarith [h1.2],
      abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  have hXeq : X = |∫ y in boxCube 2 L, G' (boxPoint b3 0 (L / 2) y) *
      D (boxPoint b3 0 (L / 2) y)| := by
    change |_ - _| = _
    rw [chain hγ₁ hb₁, chain hγ₂ hb₂]
    congr 1
    exact hcur G' hG'c hG'E
  have hint1 : ∫ y in boxCube 2 L, |G' (boxPoint b3 0 (L / 2) y)| = 1 := by
    rw [hG'def, integral_face_sepOut_bump hr hr hd₁b hd₂b, thinP_half hw0, abs_one]
  -- the points of the face where `G' ≠ 0`
  have hsupp : ∀ y : Fin 2 → ℝ, G' (boxPoint b3 0 (L / 2) y) ≠ 0 →
      |boxPoint b3 0 (L / 2) y 1 - d₁| < r ∧ |boxPoint b3 0 (L / 2) y 2 - d₂| < r := by
    intro y hy
    rw [hG'def, sepOut_apply] at hy
    exact ⟨bumpTest_ne_zero_imp hr fun h => hy (by rw [h]; ring),
      bumpTest_ne_zero_imp hr fun h => hy (by rw [h]; ring)⟩
  have hG'cont : Continuous G' := hG'c.continuous
  have hKD0 : 0 < KD := by
    have := SeparatePatchFaceContinuation3D.ssKl_nonneg (A := A) hL
    have := edgeUB_nonneg
      (G := A * (SeparatePatchFaceContinuation3D.liftValConst L c C * Bf + Bf')) hβ
    change 0 < edgeKD _ _ _ _
    unfold edgeKD; positivity
  have hptIn : ∀ y : Fin 2 → ℝ, G' (boxPoint b3 0 (L / 2) y) ≠ 0 →
      boxPoint b3 0 (L / 2) y ∈ edgeIn L σ β := by
    intro y hy
    obtain ⟨h1, h2⟩ := hsupp y hy
    obtain ⟨e0, -, -⟩ := bp_coord L y
    have h1' := abs_lt.1 h1
    have h2' := hab h2
    refine ⟨by rw [e0, sub_self, abs_zero]; linarith, by linarith, by linarith, by linarith⟩
  refine ⟨?_, fun hK0 hKs hδM => ?_⟩
  · rw [hXeq]
    refine (abs_face_integral_le hG'cont fun y hy => ?_).trans (by rw [hint1, mul_one])
    have := hbd _ (hptIn y hy) 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  -- small data: SS3 + S4d give the ball, the cone chain gives the face values
  set q := qSw L q0 q2 with hqdef
  have hqc0 : q 0 = L / 2 := by simp [hqdef, qSw]
  have hqc1 : q 1 = q0 := by simp [hqdef, qSw]
  have hqc2 : q 2 = q2 := by simp [hqdef, qSw]
  have hcube : ∀ x : R3, |x 0 - L / 2| < u → |x 1 - q 1| < u → |x 2 - q 2| < u →
      x ∈ edgeIn L σ β := by
    intro x h0 h1 h2
    rw [hqc1] at h1
    rw [hqc2] at h2
    have h1' := abs_lt.1 h1
    have h2' := hab h2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hint1' : ∫ y in boxCube 2 L, |(sepTest (thinP L w) (bumpTest r c₁) (bumpTest r c₂) ∘
      (faceIso 0 true).symm) (boxPoint b3 0 (L / 2) y)| = 1 := by
    rw [integral_face_sepOut_bump hr hr hc₁.le hc₂.le, thinP_half hw0, abs_one]
  have hH'N : tsupport (sepTest (thinP L w) (bumpTest r c₁) (bumpTest r c₂) ∘
      (faceIso 0 true).symm) ⊆ SeparatePatchFaceContinuation3D.nearN L σ := by
    refine (tsupport_sepOut_subset (tsupport_thinP hw0)
      (SeparatePatchEdgeTests3D.tsupport_bumpTest_subset hr)
      (SeparatePatchEdgeTests3D.tsupport_bumpTest_subset hr)).trans ?_
    rintro x ⟨h0, h1, h2⟩
    simp only [SeparatePatchFaceContinuation3D.nearN, Set.mem_ofPred_eq]
    have := le_abs_self c₁
    have := neg_abs_le c₁
    have := le_abs_self c₂
    have := neg_abs_le c₂
    exact ⟨abs_lt.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩,
      abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩,
      abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  have hweak : ∀ (y₀ : ℝ × ℝ) (r' : ℝ), 0 < r' → r' ≤ u / 8 → |y₀.1 - q 1| ≤ u / 2 →
      |y₀.2 - q 2| ≤ u / 2 →
      |∫ y in boxCube 2 L, patchTest L 0 y₀ r' (boxPoint b3 0 (L / 2) y) *
        D (boxPoint b3 0 (L / 2) y)| ≤ K * patchTestConst L 0 r' := by
    intro y₀ r' hr' hr'u hy1 hy2
    rw [hqc1] at hy1
    rw [hqc2] at hy2
    have hy1' := abs_le.1 hy1
    have hy2' := abs_le.1 hy2
    have hy1a := hab' hy1
    have hy2a := hab' hy2
    have hP'E : tsupport (sepTest (thinP L w) (bumpTest r' y₀.1) (bumpTest r' y₀.2) ∘
        (faceIso 0 true).symm) ⊆ edgeN L σ β β := by
      refine (tsupport_sepOut_subset (tsupport_thinP hw0)
        (SeparatePatchEdgeTests3D.tsupport_bumpTest_subset hr')
        (SeparatePatchEdgeTests3D.tsupport_bumpTest_subset hr')).trans ?_
      rintro x ⟨h0, h1, h2⟩
      rw [edgeN_eq_edgeBox]
      have := le_abs_self y₀.2
      have := neg_abs_le y₀.2
      exact ⟨abs_lt.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩, by linarith [h1.1],
        by linarith [h1.2], abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
    have hP0 : ∀ x, IsBoxBdryPoint L x → σ < x 0 → (patchTest L 0 y₀ r' ∘ swap01) x = 0 := by
      intro x _ hx
      rw [patchTest_eq_sepOut, Function.comp_apply, sepOut_apply, swap01_apply, swap01_apply]
      have e1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
      rw [e1, SlabFacePairing3D.bumpTest_eq_zero hr' (by
        rw [abs_of_nonneg (by linarith)]; linarith), mul_zero, zero_mul]
    have := face_patch_weak hL hc hγ₁ hγ₂ hb₁ hb₂ (V_D := V_D) (β := β) (R₀' := 0) hσ0.le hσL
      le_rfl hw0 hwL hw0 hwL (by linarith) hr' (y₀ := y₀) (by linarith) (by linarith) (hB r c₁)
      (hB r c₂) hbc₁ hbc₂ (D := D) (fun G hG hGs => hcur G hG hGs) hSS3 hK hH'N hP'E
      (hPV y₀ r' hr' hr'u hy1 hy2) hP0
    rwa [hint1', mul_one] at this
  have hball := ballL2_small_of_face_patch hD (R₀' := 0) (q := q) hL hu hqc0
    (by rw [hqc1]; exact hq0') (by rw [hqc2]; exact hq2') (by linarith) hKD0
    (fun x h0 h1 h2 => hΔ x (edgeIn_subset_edgeN hβ (hcube x h0 h1 h2)))
    (fun x h0 h1 h2 => hbd x (hcube x h0 h1 h2))
    (fun x h0 h1 h2 => hpd x (edgeIn_subset_edgeN hβ (hcube x
      (by rw [h0, sub_self, abs_zero]; exact hu) h1 h2)) h0) hweak hK0 hKs
  have hδ0 : 0 ≤ s4C L 0 u KD * K ^ s4θ u :=
    mul_nonneg (s4C_nonneg hu) (Real.rpow_nonneg hK _)
  rw [hXeq]
  refine (abs_face_integral_le hG'cont fun y hy => ?_).trans (by rw [hint1, mul_one])
  obtain ⟨h1, h2⟩ := hsupp y hy
  obtain ⟨e0, e1, e2⟩ := bp_coord L y
  have h1' := abs_lt.1 h1
  have h2' := hab h2
  have hyL1 : |boxPoint b3 0 (L / 2) y 1| ≤ L := by
    have := abs_lt.2 (⟨by linarith, by linarith⟩ :
      -(L / 2) < boxPoint b3 0 (L / 2) y 1 ∧ boxPoint b3 0 (L / 2) y 1 < L / 2)
    linarith
  refine abs_le_at_edge hD hL hu huL hKD0 (w := (L / 2 - σ) / 4 - β / 2) (lo := -L / 2 + 3 * β / 2)
    (hi := L / 2 - 7 * β / 2) (h := L / 2 - 3 * β / 2)
    (fun x hx => hΔ x (edgeIn_subset_edgeN hβ hx))
    (fun x hx => by
      have := hbd x hx 0 (by norm_num)
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this)
    hqc0 (by linarith) (by rw [hqc1]; linarith) (by rw [hqc1]; linarith)
    (by rw [hqc2]; linarith) (by rw [hqc1]; linarith [abs_nonneg q0])
    (by rw [hqc2]; linarith [abs_nonneg q2]) hball hδ0 hδM (by linarith) (by linarith) e0
    (by linarith) (by linarith) (by linarith) hyL1 (by linarith)

end MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapCore3D
