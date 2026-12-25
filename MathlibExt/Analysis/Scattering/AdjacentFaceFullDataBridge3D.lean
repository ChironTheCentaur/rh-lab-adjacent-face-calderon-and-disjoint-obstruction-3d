/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AffineLayerLogStability3D

/-!
# Adjacent-face log stability: the full-data bridge (PS2)

Let `γ₁, γ₂` be conductivities of the a-priori class `AffineAprioriClass` on the box
`Q_L = [-L/2, L/2]³` (`√γ` affine in the layer `{R < ‖x‖} ∩ Q_L`, coefficients unknown, core
arbitrary). Suppose that

* the local DtN data on two open patches `V_D`, `V_N` (each containing a boundary point; they may
  be disjoint) are `ε`-close (`LocalDtNClose … V_D V_N ε`), and
* the two affine layers are `K₁ ε^κ`-close (`LayersClose`), for some `κ > 0` and `K₁ ≥ 0`.

Then `|γ₁ - γ₂| ≤ K (log 1/ε)^(-(2/5)·2α/(2α+3))` on the closed box, for `ε < ε₀`, with `K` and
`ε₀` depending only on the class, the patches, `κ` and `K₁` (`log_stability_of_layersClose`).

The layer closeness is a **named hypothesis** here. For adjacent faces it is meant to come from
the noisy step A of the adjacent-face argument (PS1, with `κ = 1/24`); this file does not depend on
how it is proved.

## Route

1. Raise `ε` and `K₁ ε^κ` to `η = (K₁ + 1) ε^{min κ 1}` (`localDtNClose_mono`,
   `layersClose_mono`).
2. `AffineLayerFullData3D.full_data_of_patches`: the data are `K η^τ`-close for all `C²` inputs and
   outputs, i.e. `LocalDtNClose … univ univ ((K + 1) η^τ)` (`localDtNClose_univ_of_full`).
3. `AffineLayerLogStability3D.affine_layer_log_stability_3D` with `V_D = V_N = univ`.
4. `(K + 1) η^τ ≤ ε^{θ/2}` with `θ = min κ 1 · τ` for small `ε`, so `log 1/ε' ≥ (θ/2) log 1/ε`, and
   `t ↦ t^(-e)` is antitone.

## What is not claimed

* The layer closeness is assumed, not derived from the data.
* `K` and `ε₀` are not computed.
* No novelty is claimed.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AdjacentFaceFullDataBridge3D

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
open scoped FourierTransform
open MathlibExt.Analysis.Scattering.AffineLayerLogStability3D

/-- `LayersClose` is monotone in the bound. -/
theorem layersClose_mono {L σ η η' : ℝ} {s₁ s₂ : R3 → ℝ} {l₁ l₂ : Fin 3 → ℝ}
    (h : LayersClose L σ η s₁ s₂ l₁ l₂) (hη : η ≤ η') : LayersClose L σ η' s₁ s₂ l₁ l₂ :=
  ⟨fun x h1 h2 => (h.1 x h1 h2).trans hη, fun j => (h.2 j).trans hη⟩

/-- `LocalDtNClose` is monotone in the bound. -/
theorem localDtNClose_mono {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3} {hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)}
    {hE₁ : IsAnisoElliptic c_min C_max A₁} {hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)}
    {hE₂ : IsAnisoElliptic c_min C_max A₂} {V_D V_N : Set R3} {ε ε' : ℝ}
    (h : LocalDtNClose hL hc_min hA₁ hE₁ hA₂ hE₂ V_D V_N ε) (hε : ε ≤ ε') :
    LocalDtNClose hL hc_min hA₁ hE₁ hA₂ hE₂ V_D V_N ε' := by
  intro g k hg hk hgV hkV
  exact (h g k hg hk hgV hkV).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

/-- A bound on `dtnGap` for all `C²` inputs and outputs is `LocalDtNClose` on the whole
boundary. -/
theorem localDtNClose_univ_of_full {L c C ε : ℝ} (hL : 0 < L) (hc : 0 < c) {γ₁ γ₂ : R3 → ℝ}
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
    (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
    (H : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      |dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        ε * (‖embH1 L hL g (hg.of_le (by norm_num))‖ *
          ‖embH1 L hL h (hh.of_le (by norm_num))‖)) :
    LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
      (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) univ univ ε := by
  intro g h hg hh _ _
  have := H g h (hg.of_le (by simp)) (hh.of_le (by simp))
  rw [AffineLayerFullData3D.boxNorm_eq_norm, AffineLayerFullData3D.boxNorm_eq_norm, mul_assoc]
  exact this

/-- **Adjacent-face log stability from close layers (the full-data bridge).** For conductivities
`γ₁, γ₂` of the a-priori class on `Q_L`, open patches `V_D`, `V_N` each containing a boundary
point (possibly disjoint), a layer level `R < σ < L/2` and `κ > 0`, `K₁ ≥ 0`, there are `K, ε₀ > 0`
such that: if for every choice of affine layers of `√γ₁`, `√γ₂` the layers are `K₁ ε^κ`-close and
the local DtN data on `(V_D, V_N)` are `ε`-close, with `0 < ε < ε₀`, then
`|γ₁ - γ₂| ≤ K (log 1/ε)^(-(2/5)·2α/(2α+3))` on the closed box. -/
theorem log_stability_of_layersClose {L R c C Λ M β N α S_H σ κ K₁ : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc : 0 < c) (hcC : c ≤ C) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hN : 0 ≤ N) (hα : 0 < α) (hσR : R < σ) (hσ0 : 0 < σ) (hσL : σ < L / 2)
    (hκ : 0 < κ) (hK₁ : 0 ≤ K₁) {V_D V_N : Set R3} (hVD : IsOpen V_D) (hVN : IsOpen V_N)
    (hD : ∃ q ∈ V_D, IsBoxBdryPoint L q) (hN' : ∃ p ∈ V_N, IsBoxBdryPoint L p) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ∀ (γ₁ γ₂ : R3 → ℝ)
      (h₁ : AffineAprioriClass L R c C Λ M β N α S_H γ₁)
      (h₂ : AffineAprioriClass L R c C Λ M β N α S_H γ₂) (ε : ℝ), 0 < ε → ε < ε₀ →
      (∀ (a₁ a₂ : ℝ) (l₁ l₂ : Fin 3 → ℝ),
        AffineLayer L σ (√c) (slopeConst L C) γ₁ (fun x => √(γ₁ x)) a₁ l₁ →
        AffineLayer L σ (√c) (slopeConst L C) γ₂ (fun x => √(γ₂ x)) a₂ l₂ →
        LayersClose L σ (K₁ * ε ^ κ) (fun x => √(γ₁ x)) (fun x => √(γ₂ x)) l₁ l₂) →
      LocalDtNClose hL hc (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N ε →
      ∀ x ∈ closedBox L,
        |γ₁ x - γ₂ x| ≤ K * Real.log (1 / ε) ^ (-(2 / 5 * (2 * α / (2 * α + 3)))) := by
  have hC : 0 < C := hc.trans_le hcC
  have hm : 0 < √c := Real.sqrt_pos.2 hc
  have hA : 0 < slopeConst L C := by
    unfold slopeConst
    exact mul_pos (Real.sqrt_pos.2 hC) (by positivity)
  obtain ⟨KF, τ, hKF, hτ, HF⟩ := full_data_of_patches (σ := σ) (m := √c) (A := slopeConst L C)
    hL hc hcC hm hA hσ0 hσL hVD hVN hD hN'
  obtain ⟨q, -, hq⟩ := hD
  obtain ⟨K₈, ε₈, hK₈, hε₈, -, H₈⟩ := affine_layer_log_stability_3D (S_H := S_H) hL hRL hc hcC
    hΛ hM hβ hβ1 hN hα isOpen_univ isOpen_univ (mem_univ q) (mem_univ q) hq
  set κ₀ := min κ 1 with hκ₀_def
  have hκ₀ : 0 < κ₀ := lt_min hκ one_pos
  set θ := κ₀ * τ with hθ_def
  have hθ : 0 < θ := mul_pos hκ₀ hτ
  set B := (KF + 1) * (K₁ + 1) ^ τ with hB_def
  have hB : 0 < B := by positivity
  set e := 2 / 5 * (2 * α / (2 * α + 3)) with he_def
  have he : 0 ≤ e := by positivity
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε < 1 ∧ (K₁ + 1) * ε ^ κ₀ ≤ 1 ∧ B * ε ^ (θ / 2) ≤ 1 ∧ ε ^ (θ / 2) < ε₈ := by
    have t1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
      nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
    have t2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (K₁ + 1) * ε ^ κ₀ ≤ 1 := by
      have h := (TinyDisjointPatchLogStability3D.tendsto_rpow_zero hκ₀).const_mul (K₁ + 1)
      rw [mul_zero] at h
      exact h.eventually (eventually_le_nhds one_pos)
    have t3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), B * ε ^ (θ / 2) ≤ 1 := by
      have h := (TinyDisjointPatchLogStability3D.tendsto_rpow_zero (half_pos hθ)).const_mul B
      rw [mul_zero] at h
      exact h.eventually (eventually_le_nhds one_pos)
    have t4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ (θ / 2) < ε₈ :=
      (TinyDisjointPatchLogStability3D.tendsto_rpow_zero (half_pos hθ)).eventually
        (eventually_lt_nhds hε₈)
    filter_upwards [t1, t2, t3, t4] with ε h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ev
  refine ⟨K₈ * (θ / 2) ^ (-e), ε₀, by positivity, hε₀,
    fun γ₁ γ₂ h₁ h₂ ε hε hεε₀ hlay hdata x hx => ?_⟩
  obtain ⟨hε1, hη1, hB1, hε8⟩ := hsub ⟨hε, hεε₀⟩
  obtain ⟨a₁, l₁, A₁⟩ := h₁.toAffineLayerClass.exists_affineLayer hL hc hσR hσL
  obtain ⟨a₂, l₂, A₂⟩ := h₂.toAffineLayerClass.exists_affineLayer hL hc hσR hσL
  -- step 1: raise both bounds to `η`
  have hεpos : 0 < ε ^ κ₀ := Real.rpow_pos_of_pos hε _
  have hεκ₀ : ε ≤ ε ^ κ₀ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hε hε1.le (min_le_right κ 1)
  have hεκ : ε ^ κ ≤ ε ^ κ₀ := Real.rpow_le_rpow_of_exponent_ge hε hε1.le (min_le_left κ 1)
  have hη0 : 0 < (K₁ + 1) * ε ^ κ₀ := by positivity
  have hεη : ε ≤ (K₁ + 1) * ε ^ κ₀ := by nlinarith
  have hKη : K₁ * ε ^ κ ≤ (K₁ + 1) * ε ^ κ₀ := by
    nlinarith [Real.rpow_nonneg hε.le κ]
  have hcl := layersClose_mono (hlay a₁ a₂ l₁ l₂ A₁ A₂) hKη
  have hdη := localDtNClose_mono hL hc hdata hεη
  -- step 2: full data
  have hfull := HF γ₁ γ₂ _ _ h₁.contDiff.continuous h₂.contDiff.continuous h₁.bnd h₂.bnd a₁ a₂ l₁
    l₂ A₁ A₂ _ hη0 hη1 hcl hdη
  set η := (K₁ + 1) * ε ^ κ₀ with hη_def
  have hητ : 0 ≤ η ^ τ := Real.rpow_nonneg hη0.le _
  have hε'0 : 0 < (KF + 1) * η ^ τ := by
    have : 0 < η ^ τ := Real.rpow_pos_of_pos hη0 _
    positivity
  have hloc : LocalDtNClose hL hc (continuous_isoMat3 h₁.contDiff.continuous)
      (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
      (isAnisoElliptic_isoMat3 h₂.bnd) univ univ ((KF + 1) * η ^ τ) :=
    localDtNClose_univ_of_full hL hc _ _ h₁.bnd h₂.bnd fun g h hg hh =>
      (hfull g h hg hh).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hητ) (by positivity))
  -- step 4: the new bound is at most `ε^(θ/2)`
  have hε'eq : (KF + 1) * η ^ τ = B * ε ^ (θ / 2) * ε ^ (θ / 2) := by
    rw [mul_assoc B, ← Real.rpow_add hε, show θ / 2 + θ / 2 = κ₀ * τ by rw [hθ_def]; ring,
      hη_def, Real.mul_rpow (by positivity) hεpos.le, ← Real.rpow_mul hε.le, hB_def]
    ring
  have hε'le : (KF + 1) * η ^ τ ≤ ε ^ (θ / 2) := by
    rw [hε'eq]
    calc B * ε ^ (θ / 2) * ε ^ (θ / 2) ≤ 1 * ε ^ (θ / 2) :=
          mul_le_mul_of_nonneg_right hB1 (Real.rpow_nonneg hε.le _)
      _ = ε ^ (θ / 2) := one_mul _
  -- step 3: rung 8 on the whole boundary
  have h8 := H₈ γ₁ γ₂ h₁ h₂ _ hε'0 (hε'le.trans_lt hε8) hloc x hx
  -- step 4: the logarithms
  have hlog1 : 0 < Real.log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  have hlogpos : 0 < θ / 2 * Real.log (1 / ε) := mul_pos (half_pos hθ) hlog1
  have hlog : θ / 2 * Real.log (1 / ε) ≤ Real.log (1 / ((KF + 1) * η ^ τ)) := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv]
    have := Real.log_le_log hε'0 hε'le
    rw [Real.log_rpow hε] at this
    linarith
  calc |γ₁ x - γ₂ x| ≤ K₈ * Real.log (1 / ((KF + 1) * η ^ τ)) ^ (-e) := h8
    _ ≤ K₈ * (θ / 2 * Real.log (1 / ε)) ^ (-e) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hlogpos hlog (by linarith))
          hK₈.le
    _ = K₈ * (θ / 2) ^ (-e) * Real.log (1 / ε) ^ (-e) := by
        rw [Real.mul_rpow (half_pos hθ).le hlog1.le]
        ring

end MathlibExt.Analysis.Scattering.AdjacentFaceFullDataBridge3D
