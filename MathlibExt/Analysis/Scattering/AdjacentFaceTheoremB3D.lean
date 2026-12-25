/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AdjacentFaceCurrentContinuation3D
public import MathlibExt.Analysis.Scattering.AdjacentFaceSwap3D

/-!
# Adjacent-face Calderón uniqueness with patches anywhere on the two faces (AH106a Theorem B)

Same class as `adjacent_face_calderon_unique` (`√γ` affine, with unknown coefficients, outside a
ball of radius `R < L/2`; arbitrary core). The Dirichlet patch `V_D` meets `∂Q` only inside the
open face `{x₁ = L/2}` and the Neumann patch `V_N` only inside the open face `{x₀ = L/2}`; they may
sit anywhere on those faces, be as small as we like, and need not touch the common edge. Exact data
on `V_D × V_N` then force `γ₁ = γ₂` on the closed box.

Route (THEOREM_B.md §2):
*   Step 1 (`pairing_eq_sepOut_of_face`): an input vanishing off `V_D` vanishes on the output
    face, so rung B2 gives the local current at every point of the open output face, and rung B3
    continues the data from a small ball inside `V_N` to every step-A output test.
*   Step 2: by symmetry of the pairing and the swap `x₀ ↔ x₁` (rung B4), the same two rungs run on
    the input face, with the step-A output test as the input and a small ball inside `V_D` as the
    data patch. This gives exact data on all step-A edge tests (`EdgeTestData`).
*   Theorem A' (`adjacent_face_calderon_unique_of_edgeData`, rung B0) closes.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D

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
open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D
open MathlibExt.Analysis.Scattering.AdjacentFaceCurrent3D
open MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D
open MathlibExt.Analysis.Scattering.AdjacentFaceCurrentContinuation3D
open MathlibExt.Analysis.Scattering.AdjacentFaceSwap3D
open MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D (swap01_apply swap01_swap01)

variable {L : ℝ}

/-! ## Small facts -/

theorem embH1_congr (hL : 0 < L) {f f' : R3 → ℝ} (e : f = f') (hf : ContDiff ℝ 1 f)
    (hf' : ContDiff ℝ 1 f') : embH1 L hL f hf = embH1 L hL f' hf' := by
  subst e; rfl

/-- `pairing_swap01` with the pulled-back functions named. -/
theorem pairing_swap01_of_eq (hL : 0 < L) {c C : ℝ} (hc : 0 < c) {γ : R3 → ℝ} (hγ : Continuous γ)
    (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) {f g f' g' : R3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hf' : ContDiff ℝ 1 f') (hg' : ContDiff ℝ 1 g')
    (ef : f' = f ∘ swap01) (eg : g' = g ∘ swap01) :
    weakAnisoDtNPairing hL hc (continuous_isoMat3 (hγ.comp (faceIso 1 true).continuous))
        (isAnisoElliptic_isoMat3 (γ := γ ∘ faceIso 1 true) fun x => hb (faceIso 1 true x))
        (embH1 L hL f' hf') (embH1 L hL g' hg') =
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
        (embH1 L hL f hf) (embH1 L hL g hg) := by
  subst ef eg
  exact pairing_swap01 hL hc hγ hb hf hg

theorem sepOut_comp_swap01 (χ η₁ η₂ : ℝ → ℝ) :
    (sepTest χ η₁ η₂ ∘ (faceIso 0 true).symm) ∘ swap01 =
      sepTest χ η₁ η₂ ∘ (faceIso 1 true).symm := by
  rw [← sepIn_comp_swap01]
  funext x
  simp only [Function.comp_apply, swap01_swap01]

/-- The step-A input test vanishes on the output face. -/
theorem sepIn_eq_zero_of_face {ρ z σ : ℝ} {θ₁ θ₂ : ℝ → ℝ} (hθ : IsPatchTest L z ρ θ₁ θ₂)
    {x : R3} (hx0 : x 0 = L / 2) : (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 1 true).symm) x = 0 := by
  have h1 : (faceIso 1 true).symm x 1 = x 0 := by simp [faceIso_symm_apply]
  have hz : θ₁ (L / 2) = 0 :=
    eq_zero_of_notMem_win hθ.supp₁ (fun h => lt_irrefl _ (show L / 2 < L / 2 from h.2))
  simp only [Function.comp_apply, sepTest]
  rw [h1, hx0, hz]
  ring

theorem mem_faceN_swap01 {q : R3} (hq1 : q 1 = L / 2) (hq0 : |q 0| < L / 2)
    (hq2 : |q 2| < L / 2) : swap01 q ∈ faceN L := by
  have e0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have e1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have e2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  rw [mem_faceN, swap01_apply, swap01_apply, swap01_apply, e0, e1, e2]
  exact ⟨hq1, hq0, hq2⟩

/-- Exact data on `V_D × V_N`, with the input fixed, give exact data on every output supported in
a ball inside `V_N`. -/
theorem data_of_ball (hL : 0 < L) {c C : ℝ} (hc : 0 < c) {γ₁ γ₂ : R3 → ℝ}
    {hγ₁ : Continuous γ₁} {hγ₂ : Continuous γ₂} {hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C}
    {hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C} {V_D V_N : Set R3}
    (hdata : LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
      (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N 0)
    {g : R3 → ℝ} (hg : ContDiff ℝ ∞ g) (hgV : VanishesOffPatch L V_D g) {p : R3} {ε : ℝ}
    (hball : ball p ε ⊆ V_N) (H : R3 → ℝ) (hH : ContDiff ℝ ∞ H) (hs : tsupport H ⊆ ball p ε) :
    weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH)) =
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
        (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH)) := by
  have hd := hdata g H hg hH hgV
    (fun x _ _ hx => image_eq_zero_of_notMem_tsupport fun h => hx (hball (hs h)))
  rw [zero_mul, zero_mul] at hd
  exact sub_eq_zero.1 (abs_nonpos_iff.1 hd)

/-! ## Step 1: rungs B2 + B3 on the output face -/

/-- **Step 1.** Two affine layers, an input vanishing on the output face, and exact data on the
tests supported in one ball around a point of the open output face: the pairings agree on every
step-A output test. -/
theorem pairing_eq_sepOut_of_face (hL : 0 < L) {c C σ m A : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hσ0 : 0 < σ) (hσL : σ < L / 2) {γ₁ γ₂ s₁ s₂ : R3 → ℝ} {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
    (h₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁) (h₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂)
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
    (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) {g : R3 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → g x = 0)
    {q : R3} (hq : q ∈ faceN L) {ε : ℝ} (hε : 0 < ε)
    (hdata : ∀ H : R3 → ℝ, ∀ hH : ContDiff ℝ ∞ H, tsupport H ⊆ ball q ε →
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
          (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH)) =
        weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
          (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH)))
    {z ρ : ℝ} (hρ : 0 < ρ) (hρz : 9 * ρ ≤ L / 2 - |z|) {θ₁ θ₂ : ℝ → ℝ}
    (hθ : IsPatchTest L z ρ θ₁ θ₂) :
    weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (embH1 L hL g (contDiff_one_of_top hg))
        (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
          (contDiff_one_of_top (contDiff_sepOut L σ hθ))) =
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
        (embH1 L hL g (contDiff_one_of_top hg))
        (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
          (contDiff_one_of_top (contDiff_sepOut L σ hθ))) :=
  pairing_eq_sepOut (fun _ hp => localCurrent_of_layer hL hc hm h₁ hγ₁ hb₁ hg hg0 hp hσL)
    (fun _ hp => localCurrent_of_layer hL hc hm h₂ hγ₂ hb₂ hg hg0 hp hσL) hq hε hdata hρ hρz hσ0
    hσL hθ

/-! ## Steps 1 + 2: exact data on all step-A edge tests -/

/-- **Steps 1 and 2.** Exact data on a Dirichlet patch inside the open face `{x₁ = L/2}` and a
Neumann patch inside the open face `{x₀ = L/2}`, each containing a boundary point, give exact data
on every step-A edge test, at any admissible edge point and scale. -/
theorem edgeTestData_of_patches (hL : 0 < L) {c C σ m A : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hσ0 : 0 < σ) (hσL : σ < L / 2) {γ₁ γ₂ s₁ s₂ : R3 → ℝ} {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
    (h₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁) (h₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂)
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
    (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) {V_D V_N : Set R3} (hVD : IsOpen V_D) (hVN : IsOpen V_N)
    (hDface : ∀ x ∈ V_D, IsBoxBdryPoint L x → x 1 = L / 2 ∧ |x 0| < L / 2 ∧ |x 2| < L / 2)
    (hNface : ∀ x ∈ V_N, IsBoxBdryPoint L x → x 0 = L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2)
    (hD : ∃ q ∈ V_D, IsBoxBdryPoint L q) (hN : ∃ p ∈ V_N, IsBoxBdryPoint L p)
    (hdata : LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
      (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N 0)
    {z ρ : ℝ} (hρ : 0 < ρ) (hρz : 9 * ρ ≤ L / 2 - |z|) :
    EdgeTestData hL hc hγ₁ hγ₂ hb₁ hb₂ z ρ σ := by
  obtain ⟨q, hqV, hqb⟩ := hD
  obtain ⟨p, hpV, hpb⟩ := hN
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hVN p hpV
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hVD q hqV
  obtain ⟨hp0, hp1, hp2⟩ := hNface p hpV hpb
  obtain ⟨hq1, hq0, hq2⟩ := hDface q hqV hqb
  have hpF : p ∈ faceN L := mem_faceN.2 ⟨hp0, hp1, hp2⟩
  -- an input vanishing off `V_D` vanishes on the output face
  have hg0 : ∀ g : R3 → ℝ, VanishesOffPatch L V_D g →
      ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → g x = 0 := fun g hgV x hx hx0 =>
    hgV x hx.1 hx.2 fun hxV => by
      have h := (hDface x hxV hx).2.1
      rw [hx0] at h
      exact lt_irrefl _ (abs_lt.1 h).2
  -- Step 1, for every input vanishing off `V_D`
  have step1 : ∀ g : R3 → ℝ, ∀ hg : ContDiff ℝ ∞ g, VanishesOffPatch L V_D g →
      ∀ θ₁ θ₂ : ℝ → ℝ, ∀ hθ : IsPatchTest L z ρ θ₁ θ₂,
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
          (embH1 L hL g (contDiff_one_of_top hg))
          (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
            (contDiff_one_of_top (contDiff_sepOut L σ hθ))) =
        weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
          (embH1 L hL g (contDiff_one_of_top hg))
          (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
            (contDiff_one_of_top (contDiff_sepOut L σ hθ))) :=
    fun g hg hgV θ₁ θ₂ hθ => pairing_eq_sepOut_of_face hL hc hm hσ0 hσL h₁ h₂ hγ₁ hγ₂ hb₁ hb₂ hg
      (hg0 g hgV) hpF hε (data_of_ball hL hc (hγ₁ := hγ₁) (hγ₂ := hγ₂) (hb₁ := hb₁) (hb₂ := hb₂)
        hdata hg hgV hεV) hρ hρz hθ
  -- Step 2: the swapped conductivities, on the input face
  have hγ₁' : Continuous (γ₁ ∘ faceIso 1 true) := hγ₁.comp (faceIso 1 true).continuous
  have hγ₂' : Continuous (γ₂ ∘ faceIso 1 true) := hγ₂.comp (faceIso 1 true).continuous
  have hb₁' : ∀ x, c ≤ (γ₁ ∘ faceIso 1 true) x ∧ (γ₁ ∘ faceIso 1 true) x ≤ C :=
    fun x => hb₁ (faceIso 1 true x)
  have hb₂' : ∀ x, c ≤ (γ₂ ∘ faceIso 1 true) x ∧ (γ₂ ∘ faceIso 1 true) x ≤ C :=
    fun x => hb₂ (faceIso 1 true x)
  have hqF : swap01 q ∈ faceN L := mem_faceN_swap01 hq1 hq0 hq2
  intro θ₁ θ₂ η₁ η₂ hθ hη
  set gOut := sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm with hgOut
  set gIn := sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 1 true).symm with hgIn
  set hIn := sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm with hhIn
  set hOut := sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 0 true).symm with hhOut
  have hgOut' : ContDiff ℝ ∞ gOut := contDiff_sepOut L σ hθ
  have hgIn' : ContDiff ℝ ∞ gIn := contDiff_sepIn L σ hθ
  have hhIn' : ContDiff ℝ ∞ hIn := contDiff_sepIn L σ hη
  have hhOut' : ContDiff ℝ ∞ hOut := contDiff_sepOut L σ hη
  -- data for the swapped pair near `swap01 q`
  have hdata' : ∀ H : R3 → ℝ, ∀ hH : ContDiff ℝ ∞ H, tsupport H ⊆ ball (swap01 q) δ →
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁') (isAnisoElliptic_isoMat3 hb₁')
          (embH1 L hL gIn (contDiff_one_of_top hgIn')) (embH1 L hL H (contDiff_one_of_top hH)) =
        weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂') (isAnisoElliptic_isoMat3 hb₂')
          (embH1 L hL gIn (contDiff_one_of_top hgIn')) (embH1 L hL H (contDiff_one_of_top hH)) := by
    intro H hH hs
    have hHs : ContDiff ℝ ∞ (H ∘ swap01) := contDiff_comp_faceIso 1 true hH
    have eH : H = (H ∘ swap01) ∘ swap01 := by
      funext x; simp only [Function.comp_apply, swap01_swap01]
    have hV : VanishesOffPatch L V_D (H ∘ swap01) := fun x _ _ hx => by
      change H (swap01 x) = 0
      refine image_eq_zero_of_notMem_tsupport fun h => hx (hδV ?_)
      have := hs h
      rw [mem_ball, LinearIsometryEquiv.dist_map] at this
      exact this
    have e₁ := pairing_swap01_of_eq hL hc hγ₁ hb₁
      (contDiff_one_of_top hgOut') (contDiff_one_of_top hHs)
      (contDiff_one_of_top hgIn') (contDiff_one_of_top hH) (sepOut_comp_swap01 _ _ _).symm eH
    have e₂ := pairing_swap01_of_eq hL hc hγ₂ hb₂
      (contDiff_one_of_top hgOut') (contDiff_one_of_top hHs)
      (contDiff_one_of_top hgIn') (contDiff_one_of_top hH) (sepOut_comp_swap01 _ _ _).symm eH
    rw [e₁, e₂, weakAnisoDtNPairing_symm,
      weakAnisoDtNPairing_symm (hA_cont := continuous_isoMat3 hγ₂)]
    exact step1 _ hHs hV θ₁ θ₂ hθ
  have hgIn0 : ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → gIn x = 0 :=
    fun x _ hx0 => sepIn_eq_zero_of_face hθ hx0
  have key := pairing_eq_sepOut_of_face hL hc hm hσ0 hσL (affineLayer_swap01 h₁)
    (affineLayer_swap01 h₂) hγ₁' hγ₂' hb₁' hb₂' hgIn' hgIn0 hqF hδ hdata' hρ hρz hη
  have f₁ := pairing_swap01_of_eq hL hc hγ₁ hb₁
      (contDiff_one_of_top hgOut') (contDiff_one_of_top hhIn')
    (contDiff_one_of_top hgIn') (contDiff_one_of_top hhOut') (sepOut_comp_swap01 _ _ _).symm
    (sepIn_comp_swap01 _ _ _).symm
  have f₂ := pairing_swap01_of_eq hL hc hγ₂ hb₂
      (contDiff_one_of_top hgOut') (contDiff_one_of_top hhIn')
    (contDiff_one_of_top hgIn') (contDiff_one_of_top hhOut') (sepOut_comp_swap01 _ _ _).symm
    (sepIn_comp_swap01 _ _ _).symm
  rw [weakAnisoDtNPairing_symm, weakAnisoDtNPairing_symm (hA_cont := continuous_isoMat3 hγ₂),
    ← f₁, ← f₂]
  exact key

/-! ## Theorem B -/

/-- **Theorem B (AH106a): adjacent-face Calderón uniqueness, patches anywhere on the two faces.**
Same class as `adjacent_face_calderon_unique`: `√γᵢ` affine (coefficients unknown, possibly
different) on `{R < ‖x‖} ∩ Q_L`, arbitrary core. The Dirichlet patch `V_D` meets the boundary only
inside the open face `{x₁ = L/2}`, the Neumann patch `V_N` only inside the open face `{x₀ = L/2}`,
and each contains a boundary point; position and size are free, and neither has to touch the
common edge. Exact data on `V_D × V_N` give `γ₁ = γ₂` on the closed box. -/
theorem adjacent_face_calderon_unique_anywhere {L R c C Λ M β N α S_H : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc : 0 < c) (hcC : c ≤ C) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hN0 : 0 ≤ N) (hα : 0 < α)
    {V_D V_N : Set R3} (hVD : IsOpen V_D) (hVN : IsOpen V_N)
    (hDface : ∀ x ∈ V_D, IsBoxBdryPoint L x → x 1 = L / 2 ∧ |x 0| < L / 2 ∧ |x 2| < L / 2)
    (hNface : ∀ x ∈ V_N, IsBoxBdryPoint L x → x 0 = L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2)
    (hD : ∃ q ∈ V_D, IsBoxBdryPoint L q) (hN : ∃ p ∈ V_N, IsBoxBdryPoint L p)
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
  have hρ : 0 < L / 18 := by positivity
  have hρz : 9 * (L / 18) ≤ L / 2 - |(0 : ℝ)| := by rw [abs_zero]; linarith
  exact adjacent_face_calderon_unique_of_edgeData hL hRL hc hcC hΛ hM hβ hβ1 hN0 hα hρ hρz hVD
    hVN hD hN hc₁ hc₂
    (edgeTestData_of_patches hL hc hm hσ0 hσL h₁ h₂ _ _ _ _ hVD hVN hDface hNface hD hN hdata hρ
      hρz) hdata

/-- The ball of radius `L/4` around the centre of the face `{xⱼ = L/2}`. -/
def centrePatch (L : ℝ) (j : Fin 3) : Set R3 := ball (EuclideanSpace.single j (L / 2)) (L / 4)

theorem abs_sub_centre_lt {L : ℝ} {j : Fin 3} {x : R3} (hx : x ∈ centrePatch L j) (i : Fin 3) :
    |x i - (if i = j then L / 2 else 0)| < L / 4 := by
  have h := (abs_coord_le_norm (x - EuclideanSpace.single j (L / 2)) i).trans_lt
    (mem_ball_iff_norm.1 hx)
  have e : (x - EuclideanSpace.single j (L / 2)) i = x i - (if i = j then L / 2 else 0) := by
    simp [PiLp.single_apply]
  rwa [e] at h

/-- A boundary point in the centre patch of the face `{xⱼ = L/2}` lies in that open face. -/
theorem centrePatch_face (hL : 0 < L) {j : Fin 3} {x : R3} (hx : x ∈ centrePatch L j)
    (hb : IsBoxBdryPoint L x) : x j = L / 2 ∧ ∀ i, i ≠ j → |x i| < L / 4 := by
  have hoff : ∀ i, i ≠ j → |x i| < L / 4 := fun i hi => by
    simpa [hi] using abs_sub_centre_lt hx i
  refine ⟨?_, hoff⟩
  obtain ⟨_, k, hk⟩ := hb
  have hj := abs_sub_centre_lt hx j
  simp only [ite_true] at hj
  by_cases hkj : k = j
  · subst hkj
    rcases abs_eq (half_pos hL).le |>.1 hk with h | h
    · exact h
    · rw [h] at hj
      rw [abs_lt] at hj
      linarith [hj.1]
  · have := hoff k hkj
    linarith

theorem centrePatch_bdry (hL : 0 < L) (j : Fin 3) :
    EuclideanSpace.single j (L / 2) ∈ centrePatch L j ∧
      IsBoxBdryPoint L (EuclideanSpace.single j (L / 2)) := by
  refine ⟨mem_ball_self (by positivity), fun i => ?_, j, by simp [abs_of_pos (half_pos hL)]⟩
  by_cases h : i = j
  · subst h; simp [abs_of_pos (half_pos hL)]
  · simp [h, (half_pos hL).le]

/-- **Non-vacuity of Theorem B.** Every hypothesis of `adjacent_face_calderon_unique_anywhere` is
met by a conductivity that is not constant, `√γ = 4L + x₀` on the closed box, with
`γ₁ = γ₂ = γ`, the Dirichlet patch the ball of radius `L/4` around the centre of the face
`{x₁ = L/2}` and the Neumann patch the same ball on the face `{x₀ = L/2}`. The patches are disjoint
and stay a distance `L/4`
away from the common edge (`|x₀| < L/4` on the first, `|x₁| < L/4` on the second), so Theorem A
(half-discs at a common edge point) does not apply to them. -/
theorem adjacent_face_calderon_unique_anywhere_nonvacuous {L R : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) :
    ∃ γ : R3 → ℝ, AffineAprioriClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 0 1 0 γ ∧
      (∃ x ∈ closedBox L, ∃ y ∈ closedBox L, γ x ≠ γ y) ∧
      IsOpen (centrePatch L 1) ∧ IsOpen (centrePatch L 0) ∧
      Disjoint (centrePatch L 1) (centrePatch L 0) ∧
      (∀ x ∈ centrePatch L 1, |x 0| < L / 4) ∧ (∀ x ∈ centrePatch L 0, |x 1| < L / 4) ∧
      (∀ x ∈ centrePatch L 1, IsBoxBdryPoint L x →
        x 1 = L / 2 ∧ |x 0| < L / 2 ∧ |x 2| < L / 2) ∧
      (∀ x ∈ centrePatch L 0, IsBoxBdryPoint L x →
        x 0 = L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) ∧
      (∃ q ∈ centrePatch L 1, IsBoxBdryPoint L q) ∧ (∃ p ∈ centrePatch L 0, IsBoxBdryPoint L p) ∧
      ∀ (hc : AffineAprioriClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 0 1 0 γ),
        LocalDtNClose hL (pow_pos hL 2) (continuous_isoMat3 hc.contDiff.continuous)
          (isAnisoElliptic_isoMat3 hc.bnd) (continuous_isoMat3 hc.contDiff.continuous)
          (isAnisoElliptic_isoMat3 hc.bnd) (centrePatch L 1) (centrePatch L 0) 0 := by
  obtain ⟨γ, hγ, hsq⟩ := affineAprioriClass_witness (N := 0) (α := 1) (S_H := 0) (R := R) hL hRL
    le_rfl
  have hq4 : L / 4 < L / 2 := by linarith
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  refine ⟨γ, hγ, ?_, isOpen_ball, isOpen_ball, ?_, fun x hx => by
      simpa [h01] using abs_sub_centre_lt hx 0,
    fun x hx => by simpa [h10] using abs_sub_centre_lt hx 1, fun x hx hb => ?_, fun x hx hb => ?_,
    ⟨_, centrePatch_bdry hL 1⟩, ⟨_, centrePatch_bdry hL 0⟩, fun hc g h _ _ _ _ => by simp⟩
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
    intro x hD hN
    have a := abs_sub_centre_lt hD 1
    have b := abs_sub_centre_lt hN 1
    simp only [ite_true, h10, ite_false, sub_zero] at a b
    rw [abs_lt] at a b
    linarith [a.1, b.2]
  · obtain ⟨h1, hoff⟩ := centrePatch_face hL hx hb
    exact ⟨h1, (hoff 0 h01).trans hq4, (hoff 2 h21).trans hq4⟩
  · obtain ⟨h0, hoff⟩ := centrePatch_face hL hx hb
    exact ⟨h0, (hoff 1 h10).trans hq4, (hoff 2 h20).trans hq4⟩

end MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D
