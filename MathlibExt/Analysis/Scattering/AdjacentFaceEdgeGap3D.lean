/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AdjacentFaceStability3D

/-!
# Adjacent-face Calderón: the two affine layers from edge data with an abstract gap (SS2)

Rung SS2 of the separate-patch stability plan (`ah106a-adjface/sep-stab/LEAN_PLAN.md`). PS1
(`AdjacentFaceStability3D`) reads the layers off noisy data `LocalDtNClose … ε` on half-discs at an
edge point. With separate patches the data near the edge are only known through the face
continuations, with a bound that depends on the scale of the test. This file isolates what PS1
really uses: the pairing gap of the scale-`t` bump tests at the edge point.

* `EdgeGapLe … t p G`: the pairings of `γ₁, γ₂` on the scale-`t` bump tests centred at
  `edgeScale L z t p` (input on the face `x₁ = L/2`, output on `x₀ = L/2`) differ by at most `G`.
* `exists_edgeF_product_bound_of_gap`, `exists_abs_edgeProd_le_of_gap`: step A and Prop B with that
  gap in place of `ε ‖G‖ ‖H‖`: `|P| ≤ (M₀ + M₁ G) t³` at scale `t`.
* `abs_edgeProd_one_le_of_scales`: Lagrange at `τ, 2τ, 3τ` from a bound `B t³` on `[τ, 3τ]` only:
  `|P| ≤ 459 B τ`.
* **`exists_layersClose_of_edgeGap`**: `∃ K₁ ≥ 1` (before the conductivities) such that gaps `≤ G`
  for every scale in `[τ, 3τ]` give `LayersClose L σ (K₁ (1 + G) τ)`.

The choice of `τ` in terms of the data (`τ ≈ (log 1/ε)^{-1/(2μ)}` for separate patches) is left to
the caller: here `τ` and `G` are free.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AdjacentFaceEdgeGap3D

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
open MathlibExt.Analysis.Scattering.AdjacentFaceStability3D

/-- The pairing gap of `γ₁, γ₂` on the scale-`t` bump tests at `edgeScale L z t p`, radius
`t · (ρ/16) t³` (the tests of Prop B), is at most `G`. -/
def EdgeGapLe {L c C : ℝ} {γ₁ γ₂ : R3 → ℝ} (hL : 0 < L) (hc : 0 < c) (hγ₁ : Continuous γ₁)
    (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hγ₂ : Continuous γ₂) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
    (z ρ σ t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) (G : ℝ) : Prop :=
  ∀ (hθ : IsPatchTest L z ρ (bumpTest (t * (ρ / 16 * t ^ 3)) (edgeScale L z t p).1.1)
      (bumpTest (t * (ρ / 16 * t ^ 3)) (edgeScale L z t p).1.2))
    (hη : IsPatchTest L z ρ (bumpTest (t * (ρ / 16 * t ^ 3)) (edgeScale L z t p).2.1)
      (bumpTest (t * (ρ / 16 * t ^ 3)) (edgeScale L z t p).2.2)),
    |weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (embH1 L hL (sepTest (chiN L σ) _ _ ∘ (faceIso 1 true).symm)
          (contDiff_one_of_top (contDiff_sepIn L σ hη)))
        (embH1 L hL (sepTest (chiN L σ) _ _ ∘ (faceIso 0 true).symm)
          (contDiff_one_of_top (contDiff_sepOut L σ hθ))) -
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
        (embH1 L hL (sepTest (chiN L σ) _ _ ∘ (faceIso 1 true).symm)
          (contDiff_one_of_top (contDiff_sepIn L σ hη)))
        (embH1 L hL (sepTest (chiN L σ) _ _ ∘ (faceIso 0 true).symm)
          (contDiff_one_of_top (contDiff_sepOut L σ hθ)))| ≤ G

section StepA

variable {L z ρ : ℝ}

/-- **Step A with an abstract gap.** `exists_edgeF_product_bound_noisy` with the data hypothesis
replaced by a bound `W` on the pairing gap of the two tests themselves. -/
theorem exists_edgeF_product_bound_of_gap (hL : 0 < L) (hρ : 0 < ρ) (hρz : 9 * ρ ≤ L / 2 - |z|)
    {σ m A c C : ℝ} (hσ0 : 0 < σ) (hσL : σ < L / 2) (hm : 0 < m) (hc : 0 < c) (hmA : m ≤ A)
    (hcC : c ≤ C) :
    ∃ K, ∀ {γ₁ γ₂ s₁ s₂ : R3 → ℝ} {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
      (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
      (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
      (_hs₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁) (_hs₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂),
      ∀ θ₁ θ₂ η₁ η₂ : ℝ → ℝ, ∀ (hθ : IsPatchTest L z ρ θ₁ θ₂) (hη : IsPatchTest L z ρ η₁ η₂)
        (W : ℝ),
        |weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
            (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
              (contDiff_one_of_top (contDiff_sepIn L σ hη)))
            (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
              (contDiff_one_of_top (contDiff_sepOut L σ hθ))) -
          weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
            (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
              (contDiff_one_of_top (contDiff_sepIn L σ hη)))
            (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
              (contDiff_one_of_top (contDiff_sepOut L σ hθ)))| ≤ W →
        |∫ q, prodTest θ₁ θ₂ η₁ η₂ q * edgeF L a₁ a₂ l₁ l₂ q.1 q.2| ≤
          K * (((∫ t, |θ₁ t|) * ∫ t, |θ₂ t|) * ((∫ t, |η₁ t|) * ∫ t, |η₂ t|)) + W := by
  obtain ⟨K₁, hK₁⟩ := exists_pairing_edge_formula_unif (z := z) hL hρ hρz hσ0 hσL hm hc hmA hcC
  refine ⟨K₁ + K₁, fun {γ₁ γ₂ s₁ s₂ a₁ a₂ l₁ l₂} hγ₁ hγ₂ hb₁ hb₂ hs₁ hs₂ θ₁ θ₂ η₁ η₂ hθ
    hη W hd => ?_⟩
  have e1 := hK₁ hγ₁ hb₁ hs₁ θ₁ θ₂ η₁ η₂ hθ hη
  have e2 := hK₁ hγ₂ hb₂ hs₂ θ₁ θ₂ η₁ η₂ hθ hη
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
  have hP : |P₁ - P₂| ≤ W := hd
  have h1 : |P₁ - E₁| ≤ K₁ * N := e1
  have h2 : |P₂ - E₂| ≤ K₁ * N := e2
  calc |E₁ - E₂| = |(P₁ - P₂) - (P₁ - E₁) + (P₂ - E₂)| := by ring_nf
    _ ≤ |P₁ - P₂| + |P₁ - E₁| + |P₂ - E₂| := by
        have := abs_sub (P₁ - P₂) (P₁ - E₁)
        have := abs_add_le (P₁ - P₂ - (P₁ - E₁)) (P₂ - E₂)
        linarith
    _ ≤ W + K₁ * N + K₁ * N := by gcongr
    _ = (K₁ + K₁) * N + W := by ring

end StepA

section Scaled

set_option maxHeartbeats 1600000 in
-- long chains of `field_simp`/`nlinarith` steps in one proof
/-- **Prop B with an abstract gap.** At scale `t`, if the scale-`t` bump tests at
`edgeScale L z t p` have pairing gap `≤ G`, then `|P| ≤ (M₀ + M₁ G) t³`, with `M₀, M₁` uniform
over the class. -/
theorem exists_abs_edgeProd_le_of_gap {L z ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρz : 9 * ρ ≤ L / 2 - |z|)
    {σ m A c C : ℝ} (hσ0 : 0 < σ) (hσL : σ < L / 2) (hm : 0 < m) (hc : 0 < c) (hmA : m ≤ A)
    (hcC : c ≤ C) :
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ ∀ {γ₁ γ₂ s₁ s₂ : R3 → ℝ} {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
      (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
      (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
      (_hs₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁) (_hs₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂) {G : ℝ},
      ∀ p ∈ closedBall (baseCentre ρ) (ρ / 8), ∀ t : ℝ, 0 < t → t ≤ 1 →
      EdgeGapLe hL hc hγ₁ hb₁ hγ₂ hb₂ z ρ σ t p G →
        |edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t p)| ≤ (M₀ + M₁ * G) * t ^ 3 := by
  obtain ⟨K, hK⟩ := exists_edgeF_product_bound_of_gap (z := z) hL hρ hρz hσ0 hσL hm hc hmA hcC
  obtain ⟨Lk, kmax, kmin, hLk, hkmax0, hkmin, hLip, hkmax, hkmin'⟩ := exists_kerScaled_bounds L z hρ
  have hA : 0 < A := hm.trans_le hmA
  set Lg := 8 * A ^ 2 * kmax + A ^ 2 * Lk with hLg
  have hLg0 : 0 ≤ Lg := by positivity
  have hpi : 0 < 2 * Real.pi := by positivity
  refine ⟨(2 * Real.pi * max K 0 + Lg * (ρ / 16)) / kmin,
    2 * Real.pi / kmin, by positivity, by positivity,
    fun {γ₁ γ₂ s₁ s₂ a₁ a₂ l₁ l₂} hγ₁ hγ₂ hb₁ hb₂ hs₁ hs₂ {G} p hp t ht0 ht1 hgap => ?_⟩
  -- layer value bounds
  have hv₁ := fun x (hx : supNorm3 x ≤ L / 2) => affineFn_mem_of_layer hL hs₁ hσL.le hx
  have hv₂ := fun x (hx : supNorm3 x ≤ L / 2) => affineFn_mem_of_layer hL hs₂ hσL.le hx
  -- scales
  set δ := ρ / 16 * t ^ 3 with hδ
  set r' := t * δ with hr'
  have hδ0 : 0 < δ := by positivity
  have hr'0 : 0 < r' := by positivity
  have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht0.le ht1
  have hδρ : δ ≤ ρ / 16 := by rw [hδ]; nlinarith
  have hr't : r' ≤ t * (ρ / 16) := mul_le_mul_of_nonneg_left hδρ ht0.le
  have hr'1 : r' ≤ 1 := by
    calc r' ≤ t * (ρ / 16) := hr't
      _ ≤ 1 * 1 := by gcongr; linarith
      _ = 1 := by ring
  set c := edgeScale L z t p with hcdef
  obtain ⟨p1, p2, p3, p4⟩ := coords_of_mem_closedBall hp
  rw [abs_le] at p1 p2 p3 p4
  have hc11 : c.1.1 = L / 2 + t * p.1.1 := by simp [c, edgeScale]
  have hc12 : c.1.2 = z + t * p.1.2 := by simp [c, edgeScale]
  have hc21 : c.2.1 = L / 2 + t * p.2.1 := by simp [c, edgeScale]
  have hc22 : c.2.2 = z + t * p.2.2 := by simp [c, edgeScale]
  have w1 : ∀ x : ℝ, -(3 * ρ / 8) ≤ x → x ≤ -(ρ / 8) →
      L / 2 - 2 * ρ < L / 2 + t * x - r' ∧ L / 2 + t * x + r' < L / 2 := fun x h1 h2 => by
    constructor <;> nlinarith
  have w2 : ∀ x : ℝ, -(ρ / 8) ≤ x → x ≤ ρ / 8 →
      z - 2 * ρ < z + t * x - r' ∧ z + t * x + r' < z + 2 * ρ := fun x h1 h2 => by
    constructor <;> nlinarith
  have hθ : IsPatchTest L z ρ (bumpTest r' c.1.1) (bumpTest r' c.1.2) := by
    obtain ⟨a1, a2⟩ := w1 p.1.1 (by linarith) (by linarith)
    obtain ⟨b1, b2⟩ := w2 p.1.2 (by linarith) (by linarith)
    exact isPatchTest_bump hr'0 (by rw [hc11]; exact a1) (by rw [hc11]; exact a2)
      (by rw [hc12]; exact b1) (by rw [hc12]; exact b2)
  have hη : IsPatchTest L z ρ (bumpTest r' c.2.1) (bumpTest r' c.2.2) := by
    obtain ⟨a1, a2⟩ := w1 p.2.1 (by linarith) (by linarith)
    obtain ⟨b1, b2⟩ := w2 p.2.2 (by linarith) (by linarith)
    exact isPatchTest_bump hr'0 (by rw [hc21]; exact a1) (by rw [hc21]; exact a2)
      (by rw [hc22]; exact b1) (by rw [hc22]; exact b2)
  -- step A
  have hA' := hK hγ₁ hγ₂ hb₁ hb₂ hs₁ hs₂ _ _ _ _ hθ hη G (hgap hθ hη)
  simp only [integral_abs_bumpTest hr'0, mul_one] at hA'
  set I := ∫ q, prodTest (bumpTest r' c.1.1) (bumpTest r' c.1.2) (bumpTest r' c.2.1)
    (bumpTest r' c.2.2) q * edgeF L a₁ a₂ l₁ l₂ q.1 q.2 with hI
  have hIb : |I| ≤ max K 0 + G := by
    refine hA'.trans ?_
    gcongr
    exact le_max_left _ _
  -- approximate identity
  have hint : Integrable fun q => prodTest (bumpTest r' c.1.1) (bumpTest r' c.1.2)
      (bumpTest r' c.2.1) (bumpTest r' c.2.2) q * edgeF L a₁ a₂ l₁ l₂ q.1 q.2 := by
    have := (integrable_prodTest_mul_edgeE (contDiff_affineFn a₁ l₁).continuous hθ hη).sub
      (integrable_prodTest_mul_edgeE (contDiff_affineFn a₂ l₂).continuous hθ hη)
    refine this.congr (ae_of_all _ fun q => ?_)
    simp only [edgeF_eq, mul_sub, Pi.sub_apply]
  have hp' : p ∈ closedBall (baseCentre ρ) (3 * ρ / 16) :=
    closedBall_subset_closedBall (by linarith) hp
  have hB : |edgeF L a₁ a₂ l₁ l₂ c.1 c.2 - I| ≤ Lg * δ / t ^ 3 / (2 * Real.pi) := by
    refine abs_sub_integral_prodTest_le (F := fun q => edgeF L a₁ a₂ l₁ l₂ q.1 q.2) hr'0 c hint
      (continuous_prodTest hθ hη) (hasCompactSupport_prodTest hθ hη) fun q h1 h2 h3 h4 => ?_
    obtain ⟨q', rfl, hq'd⟩ := exists_edgeScale_preimage L z ht0 h1 h2 h3 h4
    have hq'δ : dist q' p ≤ δ := by
      rw [hr', mul_div_cancel_left₀ _ ht0.ne'] at hq'd; exact hq'd
    have hq'B : q' ∈ closedBall (baseCentre ρ) (3 * ρ / 16) := by
      rw [mem_closedBall]
      calc dist q' (baseCentre ρ) ≤ dist q' p + dist p (baseCentre ρ) := dist_triangle _ _ _
        _ ≤ ρ / 16 + ρ / 8 := add_le_add (hq'δ.trans hδρ) (mem_closedBall.1 hp)
        _ = 3 * ρ / 16 := by ring
    rw [edgeF_edgeScale L z a₁ a₂ l₁ l₂ ht0, edgeF_edgeScale L z a₁ a₂ l₁ l₂ ht0]
    obtain ⟨bP, lP⟩ := edgeProd_edgeScale_bounds (z := z) hρ hρz ht0.le ht1 hv₁ hv₂ hm hs₁.slope
        hs₂.slope hp'
      hq'B
    have hk1 := hLip p hp' q' hq'B
    have hk2 := hkmax q' hq'B
    have ht3' : 0 < t ^ 3 := by positivity
    have e : edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t p) * kerScaled L z p / t ^ 3 / (2 * Real.pi) -
        edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t q') * kerScaled L z q' / t ^ 3 / (2 * Real.pi) =
        ((edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t p) - edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t q'))
            * kerScaled L z q' +
          edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t p) * (kerScaled L z p - kerScaled L z q')) / t ^
              3 / (2 * Real.pi) := by
      ring
    rw [e, abs_div, abs_div, abs_of_pos ht3', abs_of_pos hpi]
    gcongr
    have hd : dist p q' ≤ δ := by rw [dist_comm]; exact hq'δ
    calc _ ≤ |(edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t p) - edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t
        q')) * kerScaled L z q'| +
          |edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t p) * (kerScaled L z p - kerScaled L z q')| :=
              abs_add_le _ _
      _ ≤ (8 * A ^ 2 * dist p q') * kmax + A ^ 2 * (Lk * dist p q') := by
          rw [abs_mul, abs_mul]
          gcongr
      _ = Lg * dist p q' := by rw [hLg]; ring
      _ ≤ Lg * δ := mul_le_mul_of_nonneg_left hd hLg0
  -- combine
  have hE : |edgeF L a₁ a₂ l₁ l₂ c.1 c.2| ≤
      max K 0 + G + Lg * δ / t ^ 3 / (2 * Real.pi) := by
    have := abs_sub_abs_le_abs_sub (edgeF L a₁ a₂ l₁ l₂ c.1 c.2) I
    linarith
  rw [hcdef, edgeF_edgeScale L z a₁ a₂ l₁ l₂ ht0, abs_div, abs_div, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < t ^ 3), abs_of_pos hpi] at hE
  have hkp := hkmin' p hp
  have ht3' : 0 < t ^ 3 := by positivity
  set X := max K 0 + G with hX
  have h2 : |edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t p)| * |kerScaled L z p| ≤ 2 * Real.pi * t ^ 3
      * X + Lg * δ := by
    rw [div_div, div_le_iff₀ (by positivity)] at hE
    refine hE.trans_eq ?_
    field_simp
  have h1 := (mul_le_mul_of_nonneg_left hkp (abs_nonneg _)).trans h2
  have eq1 : 2 * Real.pi * t ^ 3 * X + Lg * δ =
      (((2 * Real.pi * max K 0 + Lg * (ρ / 16)) / kmin + 2 * Real.pi / kmin * G) * t ^ 3) *
        kmin := by
    rw [hX, hδ]
    field_simp
    ring
  exact le_of_mul_le_mul_right (h1.trans_eq eq1) hkmin


/-- **Lagrange on `[τ, 3τ]`.** A bound `B t³` at `t = τ, 2τ, 3τ` gives `|P(1)| ≤ 459 B τ`. -/
theorem abs_edgeProd_one_le_of_scales {L z a₁ a₂ B τ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
    {p : (ℝ × ℝ) × (ℝ × ℝ)} (hτ : 0 < τ) (hτ3 : 3 * τ ≤ 1) (hB0 : 0 ≤ B)
    (hB : ∀ t : ℝ, τ ≤ t → t ≤ 3 * τ → |edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t p)| ≤ B * t ^ 3) :
    |edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z 1 p)| ≤ 459 * B * τ := by
  obtain ⟨c₀, c₁, c₂, hq⟩ := edgeProd_edgeScale_quad L z a₁ a₂ l₁ l₂ p
  set E := B * (3 * τ) ^ 3 with hE
  have hk : ∀ k : ℝ, 1 ≤ k → k ≤ 3 → |c₀ + c₁ * (k * τ) + c₂ * (k * τ) ^ 2| ≤ E := by
    intro k hk1 hk3
    rw [← hq]
    refine (hB _ (by nlinarith) (by nlinarith)).trans ?_
    have : (k * τ) ^ 3 ≤ (3 * τ) ^ 3 := by
      have h0 : 0 ≤ k * τ := by positivity
      exact pow_le_pow_left₀ h0 (by nlinarith) 3
    exact mul_le_mul_of_nonneg_left this hB0
  have h1 := hk 1 le_rfl (by norm_num)
  have h2 := hk 2 (by norm_num) (by norm_num)
  have h3 := hk 3 (by norm_num) le_rfl
  rw [one_mul] at h1
  have hQ := abs_quadratic_one_le hτ (by linarith) h1 h2 h3
  rw [hq 1, one_pow, mul_one, mul_one]
  refine hQ.trans_eq ?_
  rw [hE]
  field_simp
  ring

set_option maxHeartbeats 1600000 in
-- long chains of `field_simp`/`nlinarith` steps in one proof
/-- **The two affine layers from edge gaps.** If the scale-`t` edge tests have pairing gap `≤ G`
for every `t ∈ [τ, 3τ]`, then `LayersClose L σ (K₁ (1 + G) τ)`, with `K₁ ≥ 1` depending only on the
class and the geometry (chosen before the conductivities). -/
theorem exists_layersClose_of_edgeGap {L z ρ : ℝ} (hL : 0 < L) (hz : |z| < L / 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρz : 9 * ρ ≤ L / 2 - |z|)
    {σ m A c C : ℝ} (hσ0 : 0 < σ) (hσL : σ < L / 2) (hm : 0 < m) (hc : 0 < c)
    (hmA : m ≤ A) (hcC : c ≤ C) :
    ∃ K₁ : ℝ, 1 ≤ K₁ ∧ ∀ {γ₁ γ₂ s₁ s₂ : R3 → ℝ} {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
      (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
      (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
      (_hs₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁) (_hs₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂) {τ G : ℝ},
      0 < τ → 3 * τ ≤ 1 → 0 ≤ G →
      (∀ t, τ ≤ t → t ≤ 3 * τ → ∀ p ∈ closedBall (baseCentre ρ) (ρ / 8),
        EdgeGapLe hL hc hγ₁ hb₁ hγ₂ hb₂ z ρ σ t p G) →
      LayersClose L σ (K₁ * (1 + G) * τ) s₁ s₂ l₁ l₂ := by
  obtain ⟨M₀, M₁, hM₀, hM₁, hB⟩ := exists_abs_edgeProd_le_of_gap (z := z) hL hρ hρ1 hρz hσ0 hσL hm
    hc hmA hcC
  set KP := 459 * (M₀ + M₁) with hKP
  have hKP0 : 0 ≤ KP := by positivity
  have hA : 0 < A := hm.trans_le hmA
  have hS0 : 0 ≤ s5SlopeConst ρ m A := by unfold s5SlopeConst; positivity
  have hC0 : 0 ≤ s5Const L ρ m A := by unfold s5Const; positivity
  set K₁ := max 1 ((s5Const L ρ m A + 3 * (L / 2) * s5SlopeConst ρ m A + s5SlopeConst ρ m A) * KP)
    with hK₁
  refine ⟨K₁, le_max_left _ _, fun {γ₁ γ₂ s₁ s₂ a₁ a₂ l₁ l₂} hγ₁ hγ₂ hb₁ hb₂ hs₁ hs₂ {τ G} hτ hτ3
    hG hgap => ?_⟩
  set η := KP * ((1 + G) * τ) with hη
  have he0 : 0 ≤ (1 + G) * τ := by positivity
  have hη0 : 0 ≤ η := mul_nonneg hKP0 he0
  -- the product difference is small on the two discs
  have hP : ∀ y w : ℝ × ℝ, dist y (L / 2 - ρ / 4, z) < ρ / 8 → dist w (L / 2 - ρ / 4, z) < ρ / 8 →
      |affineFn a₁ l₁ (xN L y) * affineFn a₁ l₁ (facePt (L / 2) w) -
        affineFn a₂ l₂ (xN L y) * affineFn a₂ l₂ (facePt (L / 2) w)| ≤ η := by
    intro y w hy hw
    set p : (ℝ × ℝ) × (ℝ × ℝ) := (y - (L / 2, z), w - (L / 2, z))
    have hp : p ∈ closedBall (baseCentre ρ) (ρ / 8) := by
      rw [mem_closedBall, Prod.dist_eq]
      simp only [p, baseCentre]
      rw [dist_sub_edge, dist_sub_edge]
      exact max_le hy.le hw.le
    have h := abs_edgeProd_one_le_of_scales (B := (M₀ + M₁) * (1 + G)) hτ hτ3 (by positivity)
      (fun t ht1 ht3 => (hB hγ₁ hγ₂ hb₁ hb₂ hs₁ hs₂ p hp t (hτ.trans_le ht1) (by linarith)
        (hgap t ht1 ht3 p hp)).trans (by
          have ht0 : 0 ≤ t ^ 3 := by have := hτ.trans_le ht1; positivity
          have : M₀ + M₁ * G ≤ (M₀ + M₁) * (1 + G) := by nlinarith
          exact mul_le_mul_of_nonneg_right this ht0))
    have e : 459 * ((M₀ + M₁) * (1 + G)) * τ = η := by rw [hη, hKP]; ring
    rw [e] at h
    have hsc : edgeScale L z 1 p = (y, w) := by simp [edgeScale, p]
    rw [hsc] at h
    exact h
  have hv : ∀ {a : ℝ} {l : Fin 3 → ℝ} {γ s : R3 → ℝ}, AffineLayer L σ m A γ s a l →
      ∀ y : ℝ × ℝ, dist y (L / 2 - ρ / 4, z) ≤ ρ / 4 →
        (m ≤ affineFn a l (xN L y) ∧ affineFn a l (xN L y) ≤ A) ∧
          (m ≤ affineFn a l (facePt (L / 2) y) ∧ affineFn a l (facePt (L / 2) y) ≤ A) := by
    intro a l γ s h y hy
    obtain ⟨h1, h2⟩ := supNorm3_xN_le hρz hρ hy
    exact ⟨affineFn_mem_of_layer hL h hσL.le h1, affineFn_mem_of_layer hL h hσL.le h2⟩
  obtain ⟨ha, hl⟩ := abs_coeff_sub_le_of_product_close (L := L) (z := z) hρ hm hz.le hs₂.slope
    (fun y hy => ⟨(hv hs₁ y hy).1, (hv hs₂ y hy).1⟩)
    (fun w hw => ⟨(hv hs₁ w hw).2, (hv hs₂ w hw).2⟩) hP
  have hK₁' : (s5Const L ρ m A + 3 * (L / 2) * s5SlopeConst ρ m A + s5SlopeConst ρ m A) * η ≤
      K₁ * (1 + G) * τ := by
    rw [hη, ← mul_assoc, mul_assoc K₁]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) he0
  have hL2 : 0 ≤ L / 2 := by positivity
  refine ⟨fun x hx1 hx2 => ?_, fun j => ?_⟩
  · rw [hs₁.eq x hx1 hx2.le, hs₂.eq x hx1 hx2.le]
    have hxj : ∀ j, |x j| ≤ L / 2 := fun j => (abs_le_supNorm3 x j).trans hx2.le
    have hb : ∀ j, |(l₁ j - l₂ j) * x j| ≤ s5SlopeConst ρ m A * η * (L / 2) := fun j => by
      rw [abs_mul]; exact mul_le_mul (hl j) (hxj j) (abs_nonneg _) (by positivity)
    have e : a₁ + ∑ j, l₁ j * x j - (a₂ + ∑ j, l₂ j * x j) =
        (a₁ - a₂) + ((l₁ 0 - l₂ 0) * x 0 + (l₁ 1 - l₂ 1) * x 1 + (l₁ 2 - l₂ 2) * x 2) := by
      simp only [Fin.sum_univ_three]; ring
    rw [e]
    have t1 := abs_add_le (a₁ - a₂)
      ((l₁ 0 - l₂ 0) * x 0 + (l₁ 1 - l₂ 1) * x 1 + (l₁ 2 - l₂ 2) * x 2)
    have t2 := abs_add_three ((l₁ 0 - l₂ 0) * x 0) ((l₁ 1 - l₂ 1) * x 1) ((l₁ 2 - l₂ 2) * x 2)
    have := hb 0; have := hb 1; have := hb 2
    nlinarith [mul_nonneg hS0 hη0]
  · refine (hl j).trans (le_trans ?_ hK₁')
    nlinarith [mul_nonneg hC0 hη0, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hL2)
      (mul_nonneg hS0 hη0)]

/-- **The interface is met by patch data.** Data `ε`-close on patches containing the radius-`r`
half-discs at the edge point (PS1's hypothesis) give `EdgeGapLe` at every scale, with gap
`ε (C_b r'^{-3})²`, `r' = t (ρ/16) t³`. So `exists_layersClose_of_edgeGap` contains the PS1
setting. -/
theorem edgeGapLe_of_localDtNClose {L z ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρz : 9 * ρ ≤ L / 2 - |z|) {σ c C r : ℝ} (hσ0 : 0 < σ) (hσL : σ < L / 2) (hc : 0 < c)
    (hr : 5 * ρ ≤ r) {V_D V_N : Set R3}
    (hD : ∀ x, IsBoxBdryPoint L x → x 1 = L / 2 → x 0 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_D)
    (hN : ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → x 1 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_N) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
      (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) {ε : ℝ}, 0 ≤ ε →
      LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N ε →
      ∀ p : (ℝ × ℝ) × (ℝ × ℝ), ∀ t : ℝ, 0 < t → t ≤ 1 →
        EdgeGapLe hL hc hγ₁ hb₁ hγ₂ hb₂ z ρ σ t p
          (ε * (Cb * (t * (ρ / 16 * t ^ 3))⁻¹ ^ 3) * (Cb * (t * (ρ / 16 * t ^ 3))⁻¹ ^ 3)) := by
  obtain ⟨Cb, hCb0, hCb⟩ := exists_boxNorm_sepTest_bump_le hL hσL
  refine ⟨Cb, hCb0, fun {γ₁ γ₂} hγ₁ hγ₂ hb₁ hb₂ {ε} hε hdata p t ht0 ht1 hθ hη => ?_⟩
  set r' := t * (ρ / 16 * t ^ 3) with hr'
  have hr'0 : 0 < r' := by positivity
  have hr'1 : r' ≤ 1 := by
    have h3 : t ^ 3 ≤ 1 := pow_le_one₀ ht0.le ht1
    have : ρ / 16 * t ^ 3 ≤ 1 := by nlinarith
    calc r' ≤ 1 * 1 := by rw [hr']; gcongr
      _ = 1 := by ring
  have hd := hdata _ _ (contDiff_sepIn L σ hη) (contDiff_sepOut L σ hθ)
    (vanishesOffPatch_in_of hL hσL hσ0 hη hρz hρ hr hD)
    (vanishesOffPatch_out_of hL hσL hσ0 hθ hρz hρ hr hN)
  have hG := hCb 1 hr'0 hr'1 (edgeScale L z t p).2.1 (edgeScale L z t p).2.2
    (contDiff_one_of_top (contDiff_sepIn L σ hη))
  have hH := hCb 0 hr'0 hr'1 (edgeScale L z t p).1.1 (edgeScale L z t p).1.2
    (contDiff_one_of_top (contDiff_sepOut L σ hθ))
  refine hd.trans ?_
  gcongr

end Scaled

end MathlibExt.Analysis.Scattering.AdjacentFaceEdgeGap3D
