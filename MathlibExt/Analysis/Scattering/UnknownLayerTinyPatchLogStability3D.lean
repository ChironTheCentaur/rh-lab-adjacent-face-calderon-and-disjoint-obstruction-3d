/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D
public import MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D

/-!
# Calderón from tiny patches with a layer of unknown conductivity (AH106a, fourth rung)

Rungs one to three take the conductivity as known (`= 1`) in a layer along the boundary of the
box. Here the value of the layer is recovered from the data instead of being assumed.

## Results

* `boundary_value_abs_sub_le`: **no layer at all.** For continuous conductivities with values in
  `[c, C]`, `ε`-close local data on `V_D`, `V_N` give `|γ₁ p - γ₂ p| ≤ ε` at every boundary point
  `p ∈ V_D ∩ V_N`. The constant is one, and does not depend on `c`, `C` or the size of the patches.
* `unknown_layer_log_stability_3D`: conductivities that are constant off `X ⊆ B̄(0, R)`,
  `2R < L`, with constants that are not known and may differ (`UnknownLayerClass`). If the two
  patches share a boundary point, `|γ₁ x - γ₂ x| ≤ K (log (1/ε))^{-2κ/5}` at every point `x`,
  `κ = 2α/(2α+3)`.
* `unknown_layer_eq_3D`: exact data give `γ₁ = γ₂`, layer included.

## Route

1. *Concentrating inputs* (`exists_concentrating`). `Φ x = 1/‖x - y‖`, with the pole `y` outside
   the box at distance `t` from `p`, is harmonic in the box and has energy of order `1/t`, almost
   all of it close to `p`. `G` is `Φ` times a cutoff supported in the patch.
2. *The pairing reads off `γ p`* (`pairing_concentrating`): `⟨Λ_γ G, G⟩ = (γ p + o(1)) ∫ |∇G|²`,
   since `G` is within `o(1)` in energy of the solution it generates (`correction_energy_le`).
   Subtracting for `γ₁`, `γ₂` and letting `t → 0` gives the boundary value bound.
3. *Rescaling.* `p` lies in the layer, so the two layer constants differ by at most `ε`. Dividing
   each conductivity by its constant gives layers equal to `1` and data that are still
   `O(ε)`-close, and the third rung applies.

## What is not claimed

* The conductivities are still constant in the layer; a layer that varies in an unknown way is
  not covered beyond the boundary values. The patches must share a boundary point.
* Lipschitz stability of boundary values from local data, for conductivities that are merely
  continuous, is due to Alessandrini and Gaburro (arXiv 0807.0848, Theorem 2.3), by singular
  solutions of the same type. The constant one refers to the norm in which `LocalDtNClose`
  measures the data, the `H¹` norm of extensions, not to the operator norm used there.
* With no layer at all, uniqueness from an arbitrary patch in dimension three was listed as open
  by Kenig and Salo (arXiv 1302.4218, Section 8).
* `K`, `ε₀` are not computed.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D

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
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D hiding b3

/-! ## Integrals over the box -/

theorem integrableOn_box_of_continuous {L : ℝ} {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b3 L) := by
  have h := (memLp_two_μBox3_of_continuous L hf).integrable one_le_two
  exact h

theorem integral_box_le_affine {L : ℝ} {f h : R3 → ℝ} (hf : Continuous f) (hh : Continuous h)
    {a k : ℝ} (hle : ∀ x ∈ boxSetND b3 L, f x ≤ a * h x + k) :
    ∫ x in boxSetND b3 L, f x ≤
      a * (∫ x in boxSetND b3 L, h x) + k * (volume : Measure R3).real (boxSetND b3 L) := by
  have i1 : IntegrableOn (fun x => a * h x) (boxSetND b3 L) :=
    integrableOn_box_of_continuous (continuous_const.mul hh)
  have i2 : IntegrableOn (fun _ : R3 => k) (boxSetND b3 L) :=
    integrableOn_box_of_continuous continuous_const
  calc _ ≤ ∫ x in boxSetND b3 L, (a * h x + k) :=
        setIntegral_mono_on (integrableOn_box_of_continuous hf)
          (integrableOn_box_of_continuous ((continuous_const.mul hh).add continuous_const))
          (measurableSet_boxSetND b3 L) hle
    _ = _ := by
        rw [integral_add i1 i2, integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm k]

/-! ## Gradients as operator norms -/

/-- The sum of the squared partial derivatives is the squared norm of the derivative. -/
theorem sum_sq_eq_norm_sq (l : R3 →L[ℝ] ℝ) : ∑ j : Fin 3, l (b3 j) ^ 2 = ‖l‖ ^ 2 := by
  have h := b3.sum_sq_norm_inner_right ((InnerProductSpace.toDual ℝ R3).symm l)
  rw [LinearIsometryEquiv.norm_map] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, Real.norm_eq_abs, sq_abs]

theorem sum_gradVec_sq (f : R3 → ℝ) (x : R3) :
    ∑ i : Fin 3, gradVec f x i ^ 2 = ‖fderiv ℝ f x‖ ^ 2 := by
  rw [← sum_sq_eq_norm_sq]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [gradVec, b3, EuclideanSpace.basisFun_apply]

theorem norm_fderiv_green {z x : R3} (h : x ≠ z) :
    ‖fderiv ℝ (greenHarmonic3D z) x‖ = (‖x - z‖⁻¹) ^ 2 := by
  have h1 := greenHarmonic3D_grad_sq_eq h
  have h2 := sum_sq_eq_norm_sq (fderiv ℝ (greenHarmonic3D z) x)
  have h3 : ‖fderiv ℝ (greenHarmonic3D z) x‖ ^ 2 = ((‖x - z‖⁻¹) ^ 2) ^ 2 := by
    rw [← h2, h1, zpow_neg, inv_pow, inv_pow, ← pow_mul]; norm_cast
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3

/-! ## Concentrating boundary inputs -/

/-- **Concentrating inputs.** At a point `p` of an open face, inside the open set `V`, there are
smooth `G` living on the patch `V`, with Dirichlet energy as large as one likes, that differ from
a function `Φ` harmonic in the box by a function with bounded gradient, and whose size away from
`p` is bounded; none of the bounds depends on the energy. `Φ` is `x ↦ 1/‖x - y‖` with `y` outside
the box and close to `p`, and `G` is `Φ` times a cutoff. -/
theorem exists_concentrating {L : ℝ} {V : Set R3} (hV : IsOpen V) {p : R3}
    (hpV : p ∈ V) (k : Fin 3) {σ : ℝ} (hσ : |σ| = 1) (hpk : p k = σ * (L / 2))
    (hpo : ∀ a, a ≠ k → |p a| < L / 2) (hL : 0 < L) :
    ∃ (A : ℝ → ℝ) (D : ℝ) (B : ℝ → ℝ), ∀ m : ℝ, ∃ G Φ : R3 → ℝ,
      ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ Φ ∧ VanishesOffPatch L V G ∧
      (∀ x ∈ boxSetND b3 L, ∑ j : Fin 3, gradVec (fun z => gradVec Φ z j) x j = 0) ∧
      (∀ x ∈ boxSetND b3 L, ‖fderiv ℝ Φ x - fderiv ℝ G x‖ ≤ D) ∧
      (∀ δ > 0, ∀ x ∈ boxSetND b3 L, δ ≤ ‖x - p‖ → ‖fderiv ℝ G x‖ ≤ A δ) ∧
      (∀ η > 0, ∀ x ∈ boxSetND b3 L, G x ^ 2 ≤ η * ‖fderiv ℝ G x‖ ^ 2 + B η) ∧
      m ≤ ∫ x in boxSetND b3 L, ‖fderiv ℝ G x‖ ^ 2 := by
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV p hpV
  -- the cutoff
  let χ : ContDiffBump p := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨M, hM⟩ := (χ.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hχ.continuous_fderiv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p)
  set ρ := r / 4 with hρ_def
  have hρ : 0 < ρ := by linarith
  -- room for the balls inside the box
  obtain ⟨s, hs, hsL⟩ : ∃ s > 0, s ≤ L / 8 ∧ s ≤ ρ / 4 ∧ ∀ a, a ≠ k → |p a| + s < L / 2 := by
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ a, a ≠ k → |p a| + s < L / 2 := by
      refine eventually_all.2 fun a => ?_
      by_cases ha : a = k
      · exact Eventually.of_forall fun s h => absurd ha h
      · have : (0 : ℝ) < L / 2 - |p a| := by linarith [hpo a ha]
        filter_upwards [Ioo_mem_nhdsGT this] with s hs _
        linarith [hs.2]
    obtain ⟨s, h, hs⟩ := (h1.and (Ioo_mem_nhdsGT
      (lt_min (by linarith : 0 < L / 8) (by linarith : 0 < ρ / 4)))).exists
    exact ⟨s, hs.1, hs.2.le.trans (min_le_left _ _), hs.2.le.trans (min_le_right _ _), h⟩
  obtain ⟨hsL, hsρ, hsa⟩ := hsL
  refine ⟨fun δ => (2 / δ) ^ 2 + M * (2 / δ), 2 * (2 / ρ) ^ 2 + M * (2 / ρ),
    fun η => 1 / (4 * η) + (2 / ρ) ^ 2, fun m => ?_⟩
  -- the distance of the pole to the face
  obtain ⟨t, ht, hts, htm⟩ : ∃ t > 0, t ≤ s ∧ m ≤ Real.pi / 192 * t⁻¹ := by
    refine ⟨min s (Real.pi / 192 / (|m| + 1)), by positivity, min_le_left _ _, ?_⟩
    have h1 : (Real.pi / 192 / (|m| + 1))⁻¹ ≤ (min s (Real.pi / 192 / (|m| + 1)))⁻¹ :=
      inv_anti₀ (by positivity) (min_le_right _ _)
    calc m ≤ |m| + 1 := by linarith [le_abs_self m]
      _ = Real.pi / 192 * (Real.pi / 192 / (|m| + 1))⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  let ν : R3 := σ • EuclideanSpace.single k (1 : ℝ)
  have hν : ‖ν‖ = 1 := by simp [ν, norm_smul, hσ]
  have hνk : ν k = σ := by simp [ν]
  have hνa : ∀ a, a ≠ k → ν a = 0 := fun a ha => by simp [ν, ha]
  set y : R3 := p + t • ν with hy
  have hbox : ∀ x ∈ boxSetND b3 L, ∀ a, -(L / 2) < x a ∧ x a ≤ L / 2 := fun x hx a => by
    have := hx a
    simp only [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one,
      one_mul] at this
    exact ⟨by linarith [this.1], this.2⟩
  have hyt : ∀ x ∈ boxSetND b3 L, t ≤ ‖x - y‖ := fun x hx => by
    have h1 := PiLp.norm_apply_le (x - y) k
    have h2 : (x - y) k = x k - σ * (L / 2) - t * σ := by simp [hy, hνk, hpk]; ring
    have h3 : t ≤ -(σ * (x - y) k) := by
      have h4 : σ * x k ≤ L / 2 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hσ, one_mul, abs_le]
        exact ⟨(hbox x hx k).1.le, (hbox x hx k).2⟩
      have : σ * (x - y) k = σ * x k - (σ * σ) * (L / 2) - t * (σ * σ) := by rw [h2]; ring
      rw [this, hσ2]; linarith
    refine h3.trans ((neg_le_abs _).trans ?_)
    rw [abs_mul, hσ, one_mul]; exact h1
  have hyp : ‖p - y‖ = t := by
    rw [hy, sub_add_cancel_left, norm_neg, norm_smul, hν, mul_one, Real.norm_eq_abs,
      abs_of_pos ht]
  have hyδ : ∀ δ > 0, ∀ x ∈ boxSetND b3 L, δ ≤ ‖x - p‖ → ‖x - y‖⁻¹ ≤ 2 / δ := by
    intro δ hδ x hx hxp
    have h1 := hyt x hx
    have h2 : ‖x - p‖ ≤ ‖x - y‖ + t := by
      have := norm_sub_le_norm_sub_add_norm_sub x y p
      rwa [norm_sub_rev y p, hyp] at this
    rw [show 2 / δ = (δ / 2)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by linarith) (by linarith)
  -- the pole removed by a bump that is zero near the box
  let β : ContDiffBump y := ⟨t / 4, t / 2, by linarith, by linarith⟩
  let Φ : R3 → ℝ := fun x => (1 - β x) * greenHarmonic3D y x
  have hΦ : ContDiff ℝ ∞ Φ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = y
    · have : Φ =ᶠ[𝓝 x] fun _ => 0 := by
        rw [hx]
        filter_upwards [β.eventuallyEq_one] with u hu
        have hu' : β u = 1 := hu
        simp [Φ, hu']
      exact contDiffAt_const.congr_of_eventuallyEq this
    · refine (contDiffAt_const.sub β.contDiff.contDiffAt).mul ?_
      have hne : x - y ≠ 0 := sub_ne_zero.2 hx
      exact ((contDiffAt_id.sub contDiffAt_const).norm ℝ hne).inv (norm_ne_zero_iff.2 hne)
  have hΦeq : ∀ x ∈ boxSetND b3 L, Φ =ᶠ[𝓝 x] greenHarmonic3D y := fun x hx => by
    have hd : t / 2 < dist x y := by rw [dist_eq_norm]; linarith [hyt x hx]
    filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hd]
      with u hu
    have : β u = 0 := β.zero_of_le_dist (le_of_lt hu)
    simp [Φ, this]
  have hxy : ∀ x ∈ boxSetND b3 L, x ≠ y := fun x hx h => by
    have := hyt x hx; rw [h, sub_self, norm_zero] at this; linarith
  let G : R3 → ℝ := fun x => χ x * Φ x
  have hG : ContDiff ℝ ∞ G := hχ.mul hΦ
  have hΦd : ∀ x ∈ boxSetND b3 L, ‖fderiv ℝ Φ x‖ = (‖x - y‖⁻¹) ^ 2 := fun x hx => by
    rw [(hΦeq x hx).fderiv_eq, norm_fderiv_green (hxy x hx)]
  have hΦv : ∀ x ∈ boxSetND b3 L, Φ x = ‖x - y‖⁻¹ := fun x hx => (hΦeq x hx).self_of_nhds
  -- `G = Φ` close to `p`
  have hin : ∀ x, ‖x - p‖ < ρ → G =ᶠ[𝓝 x] Φ := fun x hx => by
    have hx' : x ∈ ball p ρ := by rwa [mem_ball, dist_eq_norm]
    filter_upwards [isOpen_ball.mem_nhds hx'] with u hu
    have : χ u = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hu)
    simp [G, this]
  have hGd : ∀ x ∈ boxSetND b3 L,
      ‖fderiv ℝ G x‖ ≤ (‖x - y‖⁻¹) ^ 2 + M * ‖x - y‖⁻¹ := fun x hx => by
    have h1 : fderiv ℝ G x = χ x • fderiv ℝ Φ x + Φ x • fderiv ℝ χ x :=
      ((hχ.differentiable (by simp) x).hasFDerivAt.mul
        (hΦ.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hΦd x hx, hΦv x hx, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg χ.nonneg, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      mul_comm (‖x - y‖⁻¹)]
    exact add_le_add (mul_le_of_le_one_left (by positivity) χ.le_one)
      (mul_le_mul_of_nonneg_right (hM x) (inv_nonneg.2 (norm_nonneg _)))
  have hGδ : ∀ δ > 0, ∀ x ∈ boxSetND b3 L, δ ≤ ‖x - p‖ →
      ‖fderiv ℝ G x‖ ≤ (2 / δ) ^ 2 + M * (2 / δ) := fun δ hδ x hx hxp => by
    have h1 := hyδ δ hδ x hx hxp
    refine (hGd x hx).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left h1 hM0))
    exact pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) h1 2
  refine ⟨G, Φ, hG, hΦ, ?_, ?_, ?_, hGδ, ?_, ?_⟩
  · intro x _ _ hxV
    have : χ x = 0 := χ.zero_of_le_dist (by
      by_contra h
      refine hxV (hball ?_)
      rw [mem_ball]
      have : dist x p < r / 2 := not_le.1 h
      linarith)
    simp [G, this]
  · intro x hx
    rw [← laplacian_greenHarmonic3D_eq_zero (hxy x hx)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (fun z => gradVec Φ z j) =ᶠ[𝓝 x]
        fun u => fderiv ℝ (greenHarmonic3D y) u (RoughCalderonUnrestricted3D.b3 j) := by
      filter_upwards [(hΦeq x hx).fderiv (𝕜 := ℝ)] with u hu
      have hu' : fderiv ℝ Φ u = fderiv ℝ (greenHarmonic3D y) u := hu
      simp [gradVec, hu', RoughCalderonUnrestricted3D.b3, EuclideanSpace.basisFun_apply]
    unfold gradVec at h1 ⊢
    rw [h1.fderiv_eq]
    simp [RoughCalderonUnrestricted3D.b3, EuclideanSpace.basisFun_apply]
  · intro x hx
    rcases lt_or_ge ‖x - p‖ ρ with h | h
    · rw [(hin x h).fderiv_eq, sub_self, norm_zero]; positivity
    · have h1 := hyδ ρ hρ x hx h
      have h2 := hGδ ρ hρ x hx h
      have h3 : ‖fderiv ℝ Φ x‖ ≤ (2 / ρ) ^ 2 := by
        rw [hΦd x hx]; exact pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) h1 2
      refine (norm_sub_le _ _).trans ?_
      linarith
  · intro η hη x hx
    have hGv : G x ^ 2 ≤ (‖x - y‖⁻¹) ^ 2 := by
      have : G x = χ x * ‖x - y‖⁻¹ := by simp only [G, hΦv x hx]
      rw [this, mul_pow]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ χ.nonneg χ.le_one)
    have hη4 : 0 < 1 / (4 * η) := by positivity
    rcases lt_or_ge ‖x - p‖ ρ with h | h
    · rw [(hin x h).fderiv_eq, hΦd x hx]
      set w := (‖x - y‖⁻¹) ^ 2
      have h1 : w ≤ η * w ^ 2 + 1 / (4 * η) := by
        have : 0 ≤ η * (w - 1 / (2 * η)) ^ 2 := by positivity
        have e : η * (w - 1 / (2 * η)) ^ 2 = η * w ^ 2 - w + 1 / (4 * η) := by field_simp; ring
        linarith
      have : 0 ≤ (2 / ρ) ^ 2 := by positivity
      linarith
    · have h1 := pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) (hyδ ρ hρ x hx h) 2
      have : 0 ≤ η * ‖fderiv ℝ G x‖ ^ 2 := by positivity
      linarith
  · -- the energy, on a ball inside the box
    have hsub : closedBall (p - (2 * t) • ν) t ⊆ boxSetND b3 L := by
      intro x hx a
      simp only [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one,
        one_mul]
      rw [mem_closedBall, dist_eq_norm] at hx
      have h1 := (PiLp.norm_apply_le (x - (p - (2 * t) • ν)) a).trans hx
      rw [Real.norm_eq_abs, abs_le] at h1
      by_cases ha : a = k
      · subst ha
        have h2 : (x - (p - (2 * t) • ν)) a = x a - σ * (L / 2) + 2 * t * σ := by
          simp [hνk, hpk]; ring
        rw [h2] at h1
        rcases (abs_eq (zero_le_one' ℝ)).1 hσ with h | h <;> rw [h] at h1 <;>
          exact ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩
      · have h2 : (x - (p - (2 * t) • ν)) a = x a - p a := by simp [hνa a ha]
        rw [h2] at h1
        have h3 := hsa a ha
        have h4 := abs_le.1 (le_refl |p a|)
        exact ⟨by linarith [h1.1, h4.1], by linarith [h1.2, h4.2]⟩
    have hnear : ∀ x ∈ closedBall (p - (2 * t) • ν) t, ‖x - p‖ < ρ := fun x hx => by
      rw [mem_closedBall, dist_eq_norm] at hx
      have h1 : x - p = (x - (p - (2 * t) • ν)) - (2 * t) • ν := by abel
      rw [h1]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_smul, hν, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have hGc : Continuous fun x => ‖fderiv ℝ G x‖ ^ 2 :=
      (hG.continuous_fderiv (by simp)).norm.pow 2
    have hint : IntegrableOn (fun x => ‖fderiv ℝ G x‖ ^ 2) (boxSetND b3 L) :=
      integrableOn_box_of_continuous hGc
    have hcg : EqOn (fun x => ∑ j : Fin 3, (fderiv ℝ (greenHarmonic3D (p + t • ν)) x
        (RoughCalderonUnrestricted3D.b3 j)) ^ 2) (fun x => ‖fderiv ℝ G x‖ ^ 2)
        (closedBall (p - (2 * t) • ν) t) := fun x hx => by
      change _ = ‖fderiv ℝ G x‖ ^ 2
      rw [(hin x (hnear x hx)).fderiv_eq, (hΦeq x (hsub hx)).fderiv_eq]
      exact sum_sq_eq_norm_sq _
    have hblow := greenHarmonic3D_ball_blowup_3D (x_star := p) hν ht measurableSet_closedBall
      subset_rfl ((hint.mono_set hsub).congr_fun hcg.symm measurableSet_closedBall)
    rw [setIntegral_congr_fun measurableSet_closedBall hcg] at hblow
    exact htm.trans (hblow.trans (setIntegral_mono_set hint
      (ae_of_all _ fun x => by positivity) (Filter.Eventually.of_forall hsub)))

/-! ## The DtN pairing on concentrating inputs -/

/-- The weak partial derivatives of an `H¹` function are in `L²`. -/
theorem memLp_weakGrad {L : ℝ} (e : H1Box3 L) (i : Fin 3) :
    MemLp (fun x => (e.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) 2 (μBox3 L) := by
  refine ((EuclideanSpace.proj (𝕜 := ℝ) i.succ :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).compLpL 2 (μBox3 L) e.1 |> Lp.memLp).ae_eq ?_
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) i.succ :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).coeFn_compLp e.1] with x hx
  change ((EuclideanSpace.proj (𝕜 := ℝ) i.succ).compLp e.1) x = _
  rw [hx]; rfl

theorem embH1_succ_ae {L : ℝ} (hL : 0 < L) {G : R3 → ℝ} (hG : ContDiff ℝ 1 G) :
    ∀ᵐ x ∂(μBox3 L), ∀ i : Fin 3,
      ((embH1 L hL G hG).1 x : EuclideanSpace ℝ (Fin 4)) i.succ = gradVec G x i := by
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hG)).coeFn_toLp] with x hx i
  change ((memLp_two_μBox3_of_continuous L (continuous_jet4 hG)).toLp (jet4 G) x) i.succ = _
  rw [hx]; simp [jet4]

theorem dotProduct_isoMat3 (γ : R3 → ℝ) (x : R3) (v w : Fin 3 → ℝ) :
    dotProduct v ((isoMat3 γ x).mulVec w) = γ x * ∑ i, v i * w i := by
  simp only [isoMat3, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Finset.mul_sum,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Energy of the correction.** If `Φ` is harmonic in the box, the solution with boundary input
`G` differs from `G` by a function whose energy is at most `c⁻¹ ∫ |γ ∇G - a ∇Φ|²`, for any
constant `a`. -/
theorem correction_energy_le {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {γ : R3 → ℝ}
    (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) {G Φ : R3 → ℝ} (hG : ContDiff ℝ ∞ G)
    (hΦ : ContDiff ℝ ∞ Φ)
    (hharm : ∀ x ∈ boxSetND b3 L, ∑ j : Fin 3, gradVec (fun z => gradVec Φ z j) x j = 0)
    (a : ℝ) {e : H1Box3 L} (he : e ∈ H10Box3 L hL)
    (hee : h1AnisoBilin L (isoMat3 γ) e e =
      h1AnisoBilin L (isoMat3 γ) (embH1 L hL G (contDiff_one_of_top hG)) e) :
    h1AnisoBilin L (isoMat3 γ) e e ≤
      1 / c * ∫ x in boxSetND b3 L, ‖γ x • fderiv ℝ G x - a • fderiv ℝ Φ x‖ ^ 2 := by
  set w : Fin 3 → R3 → ℝ := fun i x => (e.1 x : EuclideanSpace ℝ (Fin 4)) i.succ with hw_def
  have hw : ∀ i, MemLp (w i) 2 (μBox3 L) := memLp_weakGrad e
  set v : Fin 3 → R3 → ℝ := fun i x => γ x * gradVec G x i - a * gradVec Φ x i with hv_def
  have hgG : ∀ i, Continuous fun x => gradVec G x i :=
    continuous_gradVec_coord_h1 (contDiff_one_of_top hG)
  have hgΦ : ∀ i, Continuous fun x => gradVec Φ x i :=
    continuous_gradVec_coord_h1 (contDiff_one_of_top hΦ)
  have hvc : ∀ i, Continuous (v i) := fun i =>
    (hγ.mul (hgG i)).sub (continuous_const.mul (hgΦ i))
  have hv : ∀ i, MemLp (v i) 2 (μBox3 L) := fun i => memLp_two_μBox3_of_continuous L (hvc i)
  have hvv : ∀ x, ∑ i, v i x ^ 2 = ‖γ x • fderiv ℝ G x - a • fderiv ℝ Φ x‖ ^ 2 := fun x => by
    rw [← sum_sq_eq_norm_sq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hv_def, gradVec, b3, EuclideanSpace.basisFun_apply]
  -- the energy of `e`
  have h1 : h1AnisoBilin L (isoMat3 γ) e e = ∫ x, γ x * ∑ i, w i x ^ 2 ∂(μBox3 L) := by
    unfold h1AnisoBilin
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [dotProduct_isoMat3]
    simp only [hw_def, sq]
  have h2 : h1AnisoBilin L (isoMat3 γ) (embH1 L hL G (contDiff_one_of_top hG)) e =
      ∫ x, γ x * ∑ i, gradVec G x i * w i x ∂(μBox3 L) := by
    unfold h1AnisoBilin
    refine integral_congr_ae ?_
    filter_upwards [embH1_succ_ae hL (contDiff_one_of_top hG)] with x hx
    rw [dotProduct_isoMat3]
    simp only [hx, hw_def]
  have h3 : ∫ x, ∑ i, w i x * gradVec Φ x i ∂(μBox3 L) = 0 := by
    have hΦ2 : ContDiff ℝ 2 Φ := hΦ.of_le (by simp)
    have h := h10_green_laplacian_free_test hL he hΦ2
    rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hharm x hx, mul_zero],
      neg_zero] at h
    rw [← h]
    unfold h1AnisoBilin
    refine integral_congr_ae ?_
    filter_upwards [embH1_succ_ae hL (contDiff_one_of_top hΦ)] with x hx
    rw [Matrix.one_mulVec]
    simp only [dotProduct, hx, hw_def]
  have iw : Integrable (fun x => ∑ i, w i x ^ 2) (μBox3 L) :=
    integrable_finsetSum _ fun i _ => (hw i).integrable_sq
  have iv : Integrable (fun x => ∑ i, v i x ^ 2) (μBox3 L) :=
    integrable_finsetSum _ fun i _ => (hv i).integrable_sq
  have hC : 0 ≤ C := by linarith [(hb 0).1, (hb 0).2]
  have iγw : Integrable (fun x => γ x * ∑ i, w i x ^ 2) (μBox3 L) :=
    iw.bdd_mul hγ.aestronglyMeasurable (c := C) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hc.le.trans (hb x).1)]; exact (hb x).2)
  have iG : Integrable (fun x => γ x * ∑ i, gradVec G x i * w i x) (μBox3 L) := by
    have : (fun x => γ x * ∑ i, gradVec G x i * w i x) =
        fun x => ∑ i, (γ x * gradVec G x i) * w i x := by
      funext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    exact integrable_finsetSum _ fun i _ =>
      (memLp_two_μBox3_of_continuous L (hγ.mul (hgG i))).integrable_mul (hw i)
  have iΦ : Integrable (fun x => ∑ i, w i x * gradVec Φ x i) (μBox3 L) :=
    integrable_finsetSum _ fun i _ =>
      (hw i).integrable_mul (memLp_two_μBox3_of_continuous L (hgΦ i))
  have h4 : h1AnisoBilin L (isoMat3 γ) e e = ∫ x, ∑ i, v i x * w i x ∂(μBox3 L) := by
    rw [hee, h2, ← sub_zero (∫ x, γ x * ∑ i, gradVec G x i * w i x ∂(μBox3 L)),
      ← mul_zero a, ← h3, ← integral_const_mul, ← integral_sub iG (iΦ.const_mul a)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hv_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∫ x, ∑ i, v i x * w i x ∂(μBox3 L) ≤
      ∫ x, (1 / (2 * c) * ∑ i, v i x ^ 2 + 1 / 2 * (γ x * ∑ i, w i x ^ 2)) ∂(μBox3 L) := by
    refine integral_mono (integrable_finsetSum _ fun i _ => (hv i).integrable_mul (hw i))
      ((iv.const_mul _).add (iγw.const_mul _)) fun x => ?_
    have hp : ∀ i, v i x * w i x ≤ 1 / (2 * c) * v i x ^ 2 + c / 2 * w i x ^ 2 := fun i => by
      have h : 0 ≤ 1 / (2 * c) * (v i x - c * w i x) ^ 2 := by positivity
      have e : 1 / (2 * c) * (v i x - c * w i x) ^ 2 =
        1 / (2 * c) * v i x ^ 2 + c / 2 * w i x ^ 2 - v i x * w i x := by field_simp; ring
      linarith
    have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hp i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h6
    have h7 : c * ∑ i, w i x ^ 2 ≤ γ x * ∑ i, w i x ^ 2 :=
      mul_le_mul_of_nonneg_right (hb x).1 (Finset.sum_nonneg fun i _ => sq_nonneg _)
    dsimp only
    linarith
  rw [integral_add (iv.const_mul _) (iγw.const_mul _), integral_const_mul, integral_const_mul,
    ← h4, ← h1] at h5
  have h8 : ∫ x, ∑ i, v i x ^ 2 ∂(μBox3 L) =
      ∫ x in boxSetND b3 L, ‖γ x • fderiv ℝ G x - a • fderiv ℝ Φ x‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall hvv)
  rw [h8] at h5
  have h9 : 1 / c = 2 * (1 / (2 * c)) := by field_simp
  rw [h9, mul_assoc]
  linarith

/-- Oscillation of `γ` against a concentrating gradient: both errors are a small multiple of the
energy plus a constant. -/
theorem oscillation_le {L c C : ℝ} (hc : 0 < c) {γ : R3 → ℝ}
    (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) (p : R3) (A : ℝ → ℝ) (D : ℝ) {τ : ℝ}
    (hτ : 0 < τ) :
    ∃ K₁ K₂ : ℝ, ∀ (G Φ : R3 → ℝ) (_ : ContDiff ℝ ∞ G) (_ : ContDiff ℝ ∞ Φ),
      (∀ x ∈ boxSetND b3 L, ‖fderiv ℝ Φ x - fderiv ℝ G x‖ ≤ D) →
      (∀ δ > 0, ∀ x ∈ boxSetND b3 L, δ ≤ ‖x - p‖ → ‖fderiv ℝ G x‖ ≤ A δ) →
      ∫ x in boxSetND b3 L, |γ x - γ p| * ‖fderiv ℝ G x‖ ^ 2 ≤
          τ * (∫ x in boxSetND b3 L, ‖fderiv ℝ G x‖ ^ 2) + K₁ ∧
        ∫ x in boxSetND b3 L, ‖γ x • fderiv ℝ G x - γ p • fderiv ℝ Φ x‖ ^ 2 ≤
          4 * C * τ * (∫ x in boxSetND b3 L, ‖fderiv ℝ G x‖ ^ 2) + K₂ := by
  have hC : 0 < C := by linarith [(hb 0).1, (hb 0).2]
  obtain ⟨δ, hδ, hδγ⟩ := Metric.continuousAt_iff.1 (hγ.continuousAt (x := p)) τ hτ
  set W := (volume : Measure R3).real (boxSetND b3 L) with hW_def
  refine ⟨2 * C * A δ ^ 2 * W, (4 * C * (2 * C * A δ ^ 2) + 2 * C ^ 2 * D ^ 2) * W,
    fun G Φ hG hΦ hS hfar => ?_⟩
  set g : R3 → ℝ := fun x => ‖fderiv ℝ G x‖ with hg_def
  have hΦc : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv (by simp)
  have hGc : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  have hgc : Continuous g := hGc.norm
  set N := ∫ x in boxSetND b3 L, g x ^ 2 with hN_def
  have hosc : ∀ x, |γ x - γ p| ≤ 2 * C := fun x => by
    have := hb x; have := hb p; rw [abs_le]; constructor <;> linarith
  -- pointwise smallness of the oscillation term
  have hpt : ∀ x ∈ boxSetND b3 L, |γ x - γ p| * g x ^ 2 ≤ τ * g x ^ 2 + 2 * C * A δ ^ 2 :=
    fun x hx => by
    rcases lt_or_ge ‖x - p‖ δ with h | h
    · have h1 : |γ x - γ p| < τ := by
        have := hδγ (by rwa [dist_eq_norm] : dist x p < δ); rwa [Real.dist_eq] at this
      have h2 := mul_le_mul_of_nonneg_right h1.le (sq_nonneg (g x))
      have : 0 ≤ 2 * C * A δ ^ 2 := by positivity
      linarith
    · have h1 : g x ^ 2 ≤ A δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hfar δ hδ x hx h) 2
      have h2 : |γ x - γ p| * g x ^ 2 ≤ 2 * C * A δ ^ 2 :=
        mul_le_mul (hosc x) h1 (sq_nonneg _) (by positivity)
      have : 0 ≤ τ * g x ^ 2 := by positivity
      linarith
  have hI1 : ∫ x in boxSetND b3 L, |γ x - γ p| * g x ^ 2 ≤ τ * N + 2 * C * A δ ^ 2 * W :=
    integral_box_le_affine ((hγ.sub continuous_const).abs.mul (hgc.pow 2)) (hgc.pow 2) hpt
  have hI2 : ∫ x in boxSetND b3 L, ‖γ x • fderiv ℝ G x - γ p • fderiv ℝ Φ x‖ ^ 2 ≤
      4 * C * τ * N + (4 * C * (2 * C * A δ ^ 2) + 2 * C ^ 2 * D ^ 2) * W := by
    have hq : ∀ x ∈ boxSetND b3 L, ‖γ x • fderiv ℝ G x - γ p • fderiv ℝ Φ x‖ ^ 2 ≤
        4 * C * τ * g x ^ 2 + (4 * C * (2 * C * A δ ^ 2) + 2 * C ^ 2 * D ^ 2) := fun x hx => by
      have h1 : γ x • fderiv ℝ G x - γ p • fderiv ℝ Φ x =
          (γ x - γ p) • fderiv ℝ G x - γ p • (fderiv ℝ Φ x - fderiv ℝ G x) := by module
      have h2 : ‖γ x • fderiv ℝ G x - γ p • fderiv ℝ Φ x‖ ≤
          |γ x - γ p| * g x + C * D := by
        rw [h1]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (hc.trans_le (hb p).1)]
        exact add_le_add le_rfl (mul_le_mul (hb p).2 (hS x hx) (norm_nonneg _) hC.le)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have h4 : (|γ x - γ p| * g x + C * D) ^ 2 ≤
          2 * (|γ x - γ p| * (|γ x - γ p| * g x ^ 2)) + 2 * C ^ 2 * D ^ 2 := by
        nlinarith [sq_nonneg (|γ x - γ p| * g x - C * D)]
      have h5 : |γ x - γ p| * (|γ x - γ p| * g x ^ 2) ≤
          2 * C * (τ * g x ^ 2 + 2 * C * A δ ^ 2) :=
        mul_le_mul (hosc x) (hpt x hx) (by positivity) (by positivity)
      linarith
    have hcont : Continuous fun x => ‖γ x • fderiv ℝ G x - γ p • fderiv ℝ Φ x‖ ^ 2 :=
      ((hγ.smul hGc).sub (hΦc.const_smul (γ p))).norm.pow 2
    exact integral_box_le_affine hcont (hgc.pow 2) hq
  exact ⟨hI1, hI2⟩

/-- **The DtN pairing reads off the boundary value.** On concentrating inputs `G` at `p`,
`⟨Λ_γ G, G⟩ = (γ p + o(1)) ∫ |∇G|²` as the energy grows. -/
theorem pairing_concentrating {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {γ : R3 → ℝ}
    (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) (p : R3) (A : ℝ → ℝ) (D : ℝ) {θ : ℝ}
    (hθ : 0 < θ) :
    ∃ K : ℝ, ∀ (G Φ : R3 → ℝ) (hG : ContDiff ℝ ∞ G) (_ : ContDiff ℝ ∞ Φ),
      (∀ x ∈ boxSetND b3 L, ∑ j : Fin 3, gradVec (fun z => gradVec Φ z j) x j = 0) →
      (∀ x ∈ boxSetND b3 L, ‖fderiv ℝ Φ x - fderiv ℝ G x‖ ≤ D) →
      (∀ δ > 0, ∀ x ∈ boxSetND b3 L, δ ≤ ‖x - p‖ → ‖fderiv ℝ G x‖ ≤ A δ) →
      |weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
          (embH1 L hL G (contDiff_one_of_top hG)) (embH1 L hL G (contDiff_one_of_top hG)) -
        γ p * ∫ x in boxSetND b3 L, ‖fderiv ℝ G x‖ ^ 2| ≤
      θ * (∫ x in boxSetND b3 L, ‖fderiv ℝ G x‖ ^ 2) + K := by
  have hC : 0 < C := by linarith [(hb 0).1, (hb 0).2]
  set τ := θ / (1 + 4 * C / c) with hτ_def
  have hτ : 0 < τ := by positivity
  obtain ⟨K₁, K₂, H⟩ := oscillation_le (L := L) hc hγ hb p A D hτ
  refine ⟨K₁ + 1 / c * K₂, fun G Φ hG hΦ hharm hS hfar => ?_⟩
  obtain ⟨hI1, hI2⟩ := H G Φ hG hΦ hS hfar
  have hgc : Continuous fun x => ‖fderiv ℝ G x‖ := (hG.continuous_fderiv (by simp)).norm
  set N := ∫ x in boxSetND b3 L, ‖fderiv ℝ G x‖ ^ 2 with hN_def
  have iN : IntegrableOn (fun x => ‖fderiv ℝ G x‖ ^ 2) (boxSetND b3 L) :=
    integrableOn_box_of_continuous (hgc.pow 2)
  have hmeas := measurableSet_boxSetND b3 L
  -- the correction
  set Gh := embH1 L hL G (contDiff_one_of_top hG) with hGh
  obtain ⟨hgap, hwe⟩ := weak_aniso_dirichlet_energy_gap_H1 hL hc (continuous_isoMat3 hγ)
    (isAnisoElliptic_isoMat3 hb) (g := Gh) (w := Gh) (by rw [sub_self]; exact zero_mem _)
  set e := Gh - weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ)
    (isAnisoElliptic_isoMat3 hb) Gh with he_def
  have hemem : e ∈ H10Box3 L hL := by
    have := (H10Box3 L hL).neg_mem (weakAnisoDirichletLift_sub_mem hL hc
      (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) Gh)
    rwa [neg_sub] at this
  have hcor := correction_energy_le hL hc hγ hb hG hΦ hharm (γ p) hemem hwe
  have hee0 : 0 ≤ h1AnisoBilin L (isoMat3 γ) e e :=
    le_trans (mul_nonneg hc.le (sq_nonneg _))
      (h1AnisoBilin_ge_elliptic hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) e)
  have hBG : h1AnisoBilin L (isoMat3 γ) Gh Gh = ∫ x in boxSetND b3 L, γ x * ‖fderiv ℝ G x‖ ^ 2 := by
    rw [hGh, h1AnisoBilin_embH1]
    unfold anisoWeakBilin anisoWeakEnergy
    refine setIntegral_congr_fun hmeas fun x _ => ?_
    rw [dotProduct_isoMat3, ← sum_gradVec_sq]
    simp only [sq]
  have hdiff : |(∫ x in boxSetND b3 L, γ x * ‖fderiv ℝ G x‖ ^ 2) - γ p * N| ≤
      ∫ x in boxSetND b3 L, |γ x - γ p| * ‖fderiv ℝ G x‖ ^ 2 := by
    have i1 : IntegrableOn (fun x => γ x * ‖fderiv ℝ G x‖ ^ 2) (boxSetND b3 L) :=
      integrableOn_box_of_continuous (hγ.mul (hgc.pow 2))
    rw [hN_def, ← integral_const_mul, ← integral_sub i1 (iN.const_mul _)]
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖fderiv ℝ G x‖)]
  have hτθ : τ * N + 1 / c * (4 * C * τ * N) = θ * N := by
    rw [hτ_def]; field_simp
  have hmul := mul_le_mul_of_nonneg_left hI2 (by positivity : 0 ≤ 1 / c)
  have hP : weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) Gh Gh -
      γ p * N = ((∫ x in boxSetND b3 L, γ x * ‖fderiv ℝ G x‖ ^ 2) - γ p * N) -
        h1AnisoBilin L (isoMat3 γ) e e := by
    rw [← hBG]; linarith [hgap]
  rw [hP]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hee0]
  rw [mul_add] at hmul
  linarith

/-! ## Boundary values -/

theorem localDtNClose_mono {L c C : ℝ} {hL : 0 < L} {hc : 0 < c} {A₁ A₂ : AnisoMatR 3}
    {hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)} {hE₁ : IsAnisoElliptic c C A₁}
    {hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)} {hE₂ : IsAnisoElliptic c C A₂}
    {V_D V_N V : Set R3} {ε : ℝ} (h : LocalDtNClose hL hc hA₁ hE₁ hA₂ hE₂ V_D V_N ε)
    (hD : V ⊆ V_D) (hN : V ⊆ V_N) : LocalDtNClose hL hc hA₁ hE₁ hA₂ hE₂ V V ε :=
  fun g k hg hk hgV hkV => h g k hg hk (fun x hx hb hxV => hgV x hx hb fun h => hxV (hD h))
    fun x hx hb hxV => hkV x hx hb fun h => hxV (hN h)

/-- The boundary value bound at a point of an open face. -/
theorem abs_sub_le_of_face_point {L c C ε : ℝ} (hL : 0 < L) (hc : 0 < c) {γ₁ γ₂ : R3 → ℝ}
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
    (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) {V : Set R3} (hV : IsOpen V) (hε : 0 ≤ ε)
    (hdata : LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
      (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V V ε) {p : R3} (hpV : p ∈ V)
    (k : Fin 3) (hpk : |p k| = L / 2) (hpo : ∀ a, a ≠ k → |p a| < L / 2) :
    |γ₁ p - γ₂ p| ≤ ε := by
  obtain ⟨σ, hσ, hpσ⟩ : ∃ σ : ℝ, |σ| = 1 ∧ p k = σ * (L / 2) := by
    rcases (abs_eq (by linarith)).1 hpk with h | h
    · exact ⟨1, by simp, by rw [h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [h]; ring⟩
  obtain ⟨A, D, B, H⟩ := exists_concentrating hV hpV k hσ hpσ hpo hL
  by_contra hlt
  rw [not_le] at hlt
  set d := |γ₁ p - γ₂ p| - ε with hd_def
  have hd : 0 < d := by linarith
  set η := d / (4 * (ε + 1)) with hη_def
  have hη : 0 < η := by positivity
  have hεη : ε * η ≤ d / 4 := by
    rw [hη_def, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨K₁, H₁⟩ := pairing_concentrating hL hc hγ₁ hb₁ p A D (by positivity : 0 < d / 8)
  obtain ⟨K₂, H₂⟩ := pairing_concentrating hL hc hγ₂ hb₂ p A D (by positivity : 0 < d / 8)
  set W := (volume : Measure R3).real (boxSetND b3 L) with hW_def
  obtain ⟨G, Φ, hG, hΦ, hvan, hharm, hS, hfar, hval, hm⟩ :=
    H ((ε * (B η * W) + K₁ + K₂ + 1) / (d / 2))
  have h1 := H₁ G Φ hG hΦ hharm hS hfar
  have h2 := H₂ G Φ hG hΦ hharm hS hfar
  have h3 := hdata G G hG hG hvan hvan
  set Gh := embH1 L hL G (contDiff_one_of_top hG) with hGh
  set N := ∫ x in boxSetND b3 L, ‖fderiv ℝ G x‖ ^ 2 with hN_def
  have hnorm : boxNorm L Gh * boxNorm L Gh ≤ (η * N + B η * W) + N := by
    have h0 : 0 ≤ h1ValNormSq L Gh + h1GradNormSq L Gh := add_nonneg (sq_nonneg _) (sq_nonneg _)
    unfold boxNorm
    rw [Real.mul_self_sqrt h0, hGh, h1ValNormSq_embH1, h1GradNormSq_embH1]
    refine add_le_add ?_ (le_of_eq ?_)
    · exact integral_box_le_affine (hG.continuous.pow 2)
        ((hG.continuous_fderiv (by simp)).norm.pow 2) (hval η hη)
    · exact integral_congr_ae (Eventually.of_forall fun x => sum_gradVec_sq G x)
  have h4 : |γ₁ p - γ₂ p| * N ≤ ε * ((η * N + B η * W) + N) + 2 * (d / 8 * N) + K₁ + K₂ := by
    have hN0 : 0 ≤ N := integral_nonneg fun x => by positivity
    rw [mul_assoc] at h3
    have h3' := h3.trans (mul_le_mul_of_nonneg_left hnorm hε)
    rw [← abs_of_nonneg hN0, ← abs_mul, abs_of_nonneg hN0, sub_mul]
    rw [abs_le] at h1 h2 h3' ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3'.1, h3'.2]
  have hN0 : 0 ≤ N := integral_nonneg fun x => by positivity
  have h5 : d / 2 * N ≤ ε * (B η * W) + K₁ + K₂ := by
    have := mul_le_mul_of_nonneg_right hεη hN0
    have e : |γ₁ p - γ₂ p| = d + ε := by rw [hd_def]; ring
    rw [e] at h4
    linarith
  rw [div_le_iff₀ (by positivity)] at hm
  linarith

/-- **The overlap of the patches determines the boundary values, with constant one and with no
known layer.** Let `γ₁`, `γ₂` be continuous, with values in `[c, C]`, and nothing more. If the
local data on `V_D`, `V_N` are `ε`-close, then `|γ₁ p - γ₂ p| ≤ ε` at every point `p` of the
boundary of the box in `V_D ∩ V_N`. -/
theorem boundary_value_abs_sub_le {L c C ε : ℝ} (hL : 0 < L) (hc : 0 < c) {γ₁ γ₂ : R3 → ℝ}
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
    (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) {V_D V_N : Set R3} (hVD : IsOpen V_D) (hVN : IsOpen V_N)
    (hε : 0 ≤ ε)
    (hdata : LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
      (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N ε) {p : R3}
    (hpD : p ∈ V_D) (hpN : p ∈ V_N) (hp : IsBoxBdryPoint L p) : |γ₁ p - γ₂ p| ≤ ε := by
  obtain ⟨hpb, k, hk⟩ := hp
  have hV : IsOpen (V_D ∩ V_N) := hVD.inter hVN
  -- points of the open face converging to `p`
  let m : ℝ → R3 := fun t => WithLp.toLp 2 (fun a => if a = k then p a else (1 - t) * p a)
  have hm : Continuous m := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
    by_cases ha : a = k
    · simp only [ha, ↓reduceIte]; exact continuous_const
    · simp only [ha, ↓reduceIte]; fun_prop
  have hm0 : m 0 = p := by ext a; simp [m]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), m t ∈ V_D ∩ V_N :=
    (hm.continuousAt.eventually_mem (hV.mem_nhds (by rw [hm0]; exact ⟨hpD, hpN⟩))).filter_mono
      nhdsWithin_le_nhds
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), |γ₁ (m t) - γ₂ (m t)| ≤ ε := by
    filter_upwards [hev, Ioo_mem_nhdsGT one_pos] with t ht ht1
    refine abs_sub_le_of_face_point hL hc hγ₁ hγ₂ hb₁ hb₂ hV hε
      (localDtNClose_mono hdata inter_subset_left inter_subset_right) ht k (by simpa [m] using hk)
      fun a ha => ?_
    have h1 : m t a = (1 - t) * p a := by simp [m, ha]
    rw [h1, abs_mul, abs_of_pos (by linarith [ht1.2])]
    nlinarith [abs_nonneg (p a), hpb a, ht1.1, ht1.2]
  have hlim : Tendsto (fun t => |γ₁ (m t) - γ₂ (m t)|) (𝓝[>] (0 : ℝ)) (𝓝 |γ₁ p - γ₂ p|) := by
    have : Continuous fun t => |γ₁ (m t) - γ₂ (m t)| :=
      ((hγ₁.comp hm).sub (hγ₂.comp hm)).abs
    have h := this.tendsto 0
    rw [hm0] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim hle

/-! ## A homogeneous layer of unknown conductivity -/

open scoped FourierTransform

/-- **The class with an unknown layer.** As `AprioriClass`, except that off `X` the conductivity
is some constant, not known in advance and possibly different for each member of the class. -/
structure UnknownLayerClass (X : Set R3) (L c_min C_max M₁ M α S_H : ℝ) (γ : R3 → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 γ
  layer : ∃ a : ℝ, tsupport (fun x => γ x - a) ⊆ X
  bnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max
  grad : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ x (b3 j)| ≤ M₁
  pot : ∀ x, ‖liouvillePotentialReal γ x‖ ≤ M
  sob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ) ζ‖ ^ 2) volume
  sob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ) ζ‖ ^ 2 ≤ S_H ^ 2

/-- A layer known to be `1` is the special case `a = 1`. -/
theorem AprioriClass.toUnknownLayer {X : Set R3} {L c_min C_max M₁ M α S_H : ℝ} {γ : R3 → ℝ}
    (h : AprioriClass X L c_min C_max M₁ M α S_H γ) :
    UnknownLayerClass X L c_min C_max M₁ M α S_H γ :=
  ⟨h.contDiff, ⟨1, h.supp⟩, h.bnd, h.grad, h.pot, h.sob_int, h.sob_le⟩

/-- The Liouville potential does not see a constant factor. -/
theorem liouvillePotentialReal_div {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x)
    {a : ℝ} (ha : 0 < a) :
    liouvillePotentialReal (fun x => γ x / a) = liouvillePotentialReal γ := by
  funext x
  have hs : (realCondSqrt fun x => γ x / a) = ((Real.sqrt a : ℂ)⁻¹) • realCondSqrt γ := by
    funext y
    simp only [realCondSqrt, Pi.smul_apply, smul_eq_mul]
    rw [Real.sqrt_div (hpos y).le, div_eq_inv_mul]; push_cast; ring
  have h0 : (Real.sqrt a : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 ha).ne')
  unfold liouvillePotentialReal liouvillePotential
  rw [hs, laplacian_smul _ (contDiff_realCondSqrt hγ hpos).contDiffAt, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ h0]

section Layer

variable {X : Set R3} {R L c_min C_max M₁ M α S_H : ℝ} {γ : R3 → ℝ}

theorem eq_layer {a : ℝ} (ha : tsupport (fun x => γ x - a) ⊆ X) {x : R3} (hx : x ∉ X) :
    γ x = a :=
  sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun x => γ x - a) fun h => hx (ha h))

/-- Dividing by the value of the layer gives a member of the class with layer `1`. -/
theorem UnknownLayerClass.div_mem (h : UnknownLayerClass X L c_min C_max M₁ M α S_H γ)
    (hc : 0 < c_min) (hM₁ : 0 ≤ M₁) {a : ℝ} (ha : tsupport (fun x => γ x - a) ⊆ X)
    (hab : c_min ≤ a ∧ a ≤ C_max) :
    AprioriClass X L (c_min / C_max) (C_max / c_min) (M₁ / c_min) M α S_H
      (fun x => γ x / a) := by
  have ha0 : 0 < a := hc.trans_le hab.1
  have hpos : ∀ x, 0 < γ x := fun x => hc.trans_le (h.bnd x).1
  have hq := liouvillePotentialReal_div h.contDiff hpos ha0
  refine ⟨h.contDiff.div_const a, ?_, fun x => ⟨?_, ?_⟩, fun x hx j => ?_, ?_, ?_, ?_⟩
  · have : (fun x => γ x / a - 1) = fun x => a⁻¹ • (γ x - a) := by
      funext x; rw [smul_eq_mul]; field_simp
    rw [this]
    exact (tsupport_smul_subset_right (fun _ => a⁻¹) _).trans ha
  · exact div_le_div₀ (hpos x).le (h.bnd x).1 ha0 hab.2
  · exact div_le_div₀ (hc.le.trans (hab.1.trans hab.2)) (h.bnd x).2 hc hab.1
  · have h1 : fderiv ℝ (fun x => γ x / a) x = a⁻¹ • fderiv ℝ γ x := by
      simp only [div_eq_mul_inv]
      exact fderiv_mul_const (h.contDiff.differentiable (by norm_num) x) _
    rw [h1, smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 ha0), mul_comm,
      ← div_eq_mul_inv]
    exact div_le_div₀ hM₁ (h.grad x hx j) hc hab.1
  · rw [hq]; exact h.pot
  · rw [hq]; exact h.sob_int
  · rw [hq]; exact h.sob_le

end Layer

theorem h1AnisoBilin_isoMat3_div {L : ℝ} (γ : R3 → ℝ) (a : ℝ) (u v : H1Box3 L) :
    h1AnisoBilin L (isoMat3 fun x => γ x / a) u v = a⁻¹ * h1AnisoBilin L (isoMat3 γ) u v := by
  unfold h1AnisoBilin
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [dotProduct_isoMat3, dotProduct_isoMat3]; ring

/-- The DtN pairing is homogeneous of degree one in the conductivity. -/
theorem weakAnisoDtNPairing_div {L c C c' C' : ℝ} (hL : 0 < L) (hc : 0 < c) (hc' : 0 < c')
    {γ : R3 → ℝ} (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) {a : ℝ}
    (hγ' : Continuous fun x => γ x / a) (hb' : ∀ x, c' ≤ γ x / a ∧ γ x / a ≤ C')
    (g h : H1Box3 L) :
    weakAnisoDtNPairing hL hc' (continuous_isoMat3 hγ') (isAnisoElliptic_isoMat3 hb') g h =
      a⁻¹ * weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) g h := by
  unfold weakAnisoDtNPairing
  rw [← weakAnisoDirichletLift_unique hL hc' (continuous_isoMat3 hγ')
    (isAnisoElliptic_isoMat3 hb')
    (weakAnisoDirichletLift_sub_mem hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) g)
    fun e he => by
      rw [h1AnisoBilin_isoMat3_div, weakAnisoDirichletLift_harmonic hL hc (continuous_isoMat3 hγ)
        (isAnisoElliptic_isoMat3 hb) g e he, mul_zero]]
  exact h1AnisoBilin_isoMat3_div γ a _ _

/-- The DtN pairing is bounded by the `H¹` norms. -/
theorem abs_pairing_le {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {γ : R3 → ℝ}
    (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) (g h : H1Box3 L) :
    |weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) g h| ≤
      C ^ 2 / c * (boxNorm L g * boxNorm L h) := by
  have hC : 0 < C := by linarith [(hb 0).1, (hb 0).2]
  have hE := isAnisoElliptic_isoMat3 hb
  have hA := continuous_isoMat3 hγ
  set u := weakAnisoDirichletLift hL hc hA hE g with hu
  have hle : ∀ w : H1Box3 L, Real.sqrt (h1GradNormSq L w) ≤ boxNorm L w := fun w =>
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have h1 : h1AnisoBilin L (isoMat3 γ) u u = h1AnisoBilin L (isoMat3 γ) u g := by
    have := weakAnisoDirichletLift_harmonic hL hc hA hE g _
      (weakAnisoDirichletLift_sub_mem hL hc hA hE g)
    rw [h1AnisoBilin_sub_right hc hA hE] at this
    linarith
  set U := Real.sqrt (h1GradNormSq L u) with hU
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hg0 : 0 ≤ Real.sqrt (h1GradNormSq L g) := Real.sqrt_nonneg _
  have h2 : c * U ^ 2 ≤ C * U * Real.sqrt (h1GradNormSq L g) := by
    have hU2 : U ^ 2 = h1GradNormSq L u := Real.sq_sqrt (sq_nonneg _)
    rw [hU2]
    calc _ ≤ h1AnisoBilin L (isoMat3 γ) u u := h1AnisoBilin_ge_elliptic hc hA hE u
      _ ≤ _ := by rw [h1]; exact (le_abs_self _).trans (abs_h1AnisoBilin_le hc hA hE u g)
  have h3 : U ≤ C / c * Real.sqrt (h1GradNormSq L g) := by
    rcases hU0.eq_or_lt with h | h
    · rw [← h]; positivity
    · rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith
  refine (abs_h1AnisoBilin_le hc hA hE u h).trans ?_
  calc C * U * Real.sqrt (h1GradNormSq L h)
      ≤ C * (C / c * boxNorm L g) * boxNorm L h :=
        mul_le_mul (mul_le_mul_of_nonneg_left (h3.trans
          (mul_le_mul_of_nonneg_left (hle g) (by positivity))) hC.le) (hle h)
          (Real.sqrt_nonneg _) (mul_nonneg hC.le (mul_nonneg (by positivity)
            (Real.sqrt_nonneg _)))
    _ = _ := by ring

/-- `ε ≤ κ^κ (log (1/ε))^{-κ}`: a Lipschitz error is below any logarithmic one. -/
theorem le_mul_log_rpow {ε κ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hκ : 0 < κ) :
    ε ≤ κ ^ κ * Real.log (1 / ε) ^ (-κ) := by
  have hl : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε hε1)
  have h1 := Real.log_le_rpow_div (one_div_pos.2 hε).le (one_div_pos.2 hκ)
  have h2 := Real.rpow_le_rpow hl.le h1 hκ.le
  have h3 : ((1 / ε) ^ (1 / κ) / (1 / κ)) ^ κ = κ ^ κ * (1 / ε) := by
    rw [div_div_eq_mul_div, div_one, Real.mul_rpow (by positivity) hκ.le,
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hκ.ne', Real.rpow_one, mul_comm]
  rw [h3] at h2
  rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hl _)]
  calc ε * Real.log (1 / ε) ^ κ ≤ ε * (κ ^ κ * (1 / ε)) := mul_le_mul_of_nonneg_left h2 hε.le
    _ = κ ^ κ := by field_simp

/-- Dividing both conductivities by the value of their layer keeps the data close. -/
theorem localDtNClose_div {L c C ε : ℝ} (hL : 0 < L) (hc : 0 < c) (hcC : c ≤ C) {γ₁ γ₂ : R3 → ℝ}
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
    (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) {V_D V_N : Set R3} (hε : 0 ≤ ε)
    (hdata : LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
      (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N ε) {a₁ a₂ : ℝ}
    (ha₁ : c ≤ a₁) (ha₂ : c ≤ a₂) (ha : |a₁ - a₂| ≤ ε) {c' C' : ℝ} (hc' : 0 < c')
    (hγ₁' : Continuous fun x => γ₁ x / a₁) (hγ₂' : Continuous fun x => γ₂ x / a₂)
    (hb₁' : ∀ x, c' ≤ γ₁ x / a₁ ∧ γ₁ x / a₁ ≤ C') (hb₂' : ∀ x, c' ≤ γ₂ x / a₂ ∧ γ₂ x / a₂ ≤ C') :
    LocalDtNClose hL hc' (continuous_isoMat3 hγ₁') (isAnisoElliptic_isoMat3 hb₁')
      (continuous_isoMat3 hγ₂') (isAnisoElliptic_isoMat3 hb₂') V_D V_N
      ((1 / c + C ^ 2 / c ^ 3) * ε) := by
  intro g h hg hh hgV hhV
  have h1 := hdata g h hg hh hgV hhV
  have h2 := abs_pairing_le hL hc hγ₂ hb₂ (embH1 L hL g (contDiff_one_of_top hg))
    (embH1 L hL h (contDiff_one_of_top hh))
  rw [weakAnisoDtNPairing_div hL hc hc' hγ₁ hb₁ hγ₁' hb₁',
    weakAnisoDtNPairing_div hL hc hc' hγ₂ hb₂ hγ₂' hb₂']
  set P₁ := weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
    (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL h (contDiff_one_of_top hh))
  set P₂ := weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
    (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL h (contDiff_one_of_top hh))
  rw [mul_assoc] at h1 ⊢
  set n := boxNorm L (embH1 L hL g (contDiff_one_of_top hg)) *
    boxNorm L (embH1 L hL h (contDiff_one_of_top hh))
  have hn : 0 ≤ n := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have p₁ : 0 < a₁ := hc.trans_le ha₁
  have p₂ : 0 < a₂ := hc.trans_le ha₂
  have hC : 0 < C := hc.trans_le hcC
  have e1 : a₁⁻¹ * P₁ - a₂⁻¹ * P₂ = a₁⁻¹ * (P₁ - P₂) + (a₁⁻¹ - a₂⁻¹) * P₂ := by ring
  have h3 : |a₁⁻¹ - a₂⁻¹| ≤ ε / c ^ 2 := by
    rw [inv_sub_inv p₁.ne' p₂.ne', abs_div, abs_of_pos (mul_pos p₁ p₂), abs_sub_comm]
    exact div_le_div₀ hε ha (by positivity) (by rw [sq]; exact mul_le_mul ha₁ ha₂ hc.le p₁.le)
  rw [e1]
  calc _ ≤ |a₁⁻¹ * (P₁ - P₂)| + |(a₁⁻¹ - a₂⁻¹) * P₂| := abs_add_le _ _
    _ ≤ c⁻¹ * (ε * n) + ε / c ^ 2 * (C ^ 2 / c * n) := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 p₁)]
        exact add_le_add (mul_le_mul (inv_anti₀ hc ha₁) h1 (abs_nonneg _) (by positivity))
          (mul_le_mul h3 h2 (abs_nonneg _) (by positivity))
    _ = _ := by field_simp

/-- **Log stability with a layer of unknown conductivity (AH106a, fourth rung).** Let the open
sets `V_D`, `V_N` share a point of the boundary of the box; they may be as small as one likes.
Off `X ⊆ B̄(0, R)`, `2R < L`, each conductivity is constant, but the constant is not known and may
differ between the two. There are `K` and `ε₀ > 0`, depending only on the patches, the box and
the class, such that `ε`-close data, `ε < ε₀`, give at every point `x`

`|γ₁ x - γ₂ x| ≤ K (log (1/ε))^{-2κ/5}`, `κ = 2α/(2α+3)`. -/
theorem unknown_layer_log_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) (hM₁ : 0 ≤ M₁)
    (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) {V_D V_N : Set R3} (hVD : IsOpen V_D)
    (hVN : IsOpen V_N) (hDN : ∃ p ∈ V_D ∩ V_N, IsBoxBdryPoint L p) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ (γ₁ γ₂ : R3 → ℝ)
      (h₁ : UnknownLayerClass X L c_min C_max M₁ M α S_H γ₁)
      (h₂ : UnknownLayerClass X L c_min C_max M₁ M α S_H γ₂) (ε : ℝ), 0 < ε → ε < ε₀ →
      LocalDtNClose hL hc_min (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N ε →
      ∀ x, |γ₁ x - γ₂ x| ≤ K * Real.log (1 / ε) ^ (-(2 / 5 * (2 * α / (2 * α + 3)))) := by
  obtain ⟨p, ⟨hpD, hpN⟩, hp⟩ := hDN
  have hC : 0 < C_max := hc_min.trans_le hc_le
  have hcC' : c_min / C_max ≤ C_max / c_min :=
    (div_le_one_of_le₀ hc_le hC.le).trans ((one_le_div hc_min).2 hc_le)
  obtain ⟨K, ε₁, hK, hε₁, hε₁1, H⟩ := any_face_patch_sup_log_stability_3D hX hR hXsub hRL hL
    (div_pos hc_min hC) hcC' (div_nonneg hM₁ hc_min.le) hM hα hSH hVD hVN ⟨p, hpD, hp⟩
    ⟨p, hpN, hp⟩
  set κ := 2 / 5 * (2 * α / (2 * α + 3)) with hκ_def
  have hκ : 0 < κ := by positivity
  set T := 1 / c_min + C_max ^ 2 / c_min ^ 3 with hT_def
  have hT : 0 < T := by positivity
  obtain ⟨ε₂, hε₂, hlog⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_log_inv_ge hT one_pos)
  have hε₂ : 0 < ε₂ := hε₂
  refine ⟨C_max * (K * (1 / 2) ^ (-κ)) + C_max / c_min * κ ^ κ, min ε₂ (min (ε₁ / T) 1),
    by positivity, lt_min hε₂ (lt_min (by positivity) one_pos),
    (min_le_right _ _).trans (min_le_right _ _), fun γ₁ γ₂ h₁ h₂ ε hε hlt hdata x => ?_⟩
  have l2 : ε < ε₂ := hlt.trans_le (min_le_left _ _)
  have l1 : T * ε < ε₁ := by
    have := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rwa [lt_div_iff₀ hT, mul_comm] at this
  have l3 : ε < 1 := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- the patch point lies in the layer
  have hpX : p ∉ X := fun h => by
    have h1 := mem_closedBall_zero_iff.1 (hXsub h)
    obtain ⟨-, k, hk⟩ := hp
    have h2 := PiLp.norm_apply_le p k
    rw [Real.norm_eq_abs, hk] at h2
    linarith
  obtain ⟨a₁, ha₁⟩ := h₁.layer
  obtain ⟨a₂, ha₂⟩ := h₂.layer
  have e₁ : γ₁ p = a₁ := eq_layer ha₁ hpX
  have e₂ : γ₂ p = a₂ := eq_layer ha₂ hpX
  have b₁ : c_min ≤ a₁ ∧ a₁ ≤ C_max := e₁ ▸ h₁.bnd p
  have b₂ : c_min ≤ a₂ ∧ a₂ ≤ C_max := e₂ ▸ h₂.bnd p
  have ha : |a₁ - a₂| ≤ ε := by
    rw [← e₁, ← e₂]
    exact boundary_value_abs_sub_le hL hc_min h₁.contDiff.continuous h₂.contDiff.continuous
      h₁.bnd h₂.bnd hVD hVN hε.le hdata hpD hpN hp
  have m₁ := h₁.div_mem hc_min hM₁ ha₁ b₁
  have m₂ := h₂.div_mem hc_min hM₁ ha₂ b₂
  have hx := H _ _ m₁ m₂ (T * ε) (by positivity) l1
    (localDtNClose_div hL hc_min hc_le h₁.contDiff.continuous h₂.contDiff.continuous h₁.bnd
      h₂.bnd hε.le hdata b₁.1 b₂.1 ha _ m₁.contDiff.continuous m₂.contDiff.continuous
      m₁.bnd m₂.bnd) x
  -- the logarithms
  have hl : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε l3)
  have hl2 : 1 / 2 * Real.log (1 / ε) ≤ Real.log (1 / (T * ε)) := by
    have := hlog (show ε ∈ Ioo 0 ε₂ from ⟨hε, l2⟩)
    simpa using this
  have hx' : |γ₁ x / a₁ - γ₂ x / a₂| ≤ K * (1 / 2) ^ (-κ) * Real.log (1 / ε) ^ (-κ) := by
    refine hx.trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) hl.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hl2 (by linarith)) hK.le
  have hεl := le_mul_log_rpow hε l3 hκ
  have p₁ : 0 < a₁ := hc_min.trans_le b₁.1
  have p₂ : 0 < a₂ := hc_min.trans_le b₂.1
  have e : γ₁ x - γ₂ x = a₁ * (γ₁ x / a₁ - γ₂ x / a₂) + γ₂ x / a₂ * (a₁ - a₂) := by
    field_simp; ring
  rw [e]
  have hq : |γ₂ x / a₂| ≤ C_max / c_min := by
    rw [abs_of_pos (div_pos (hc_min.trans_le (h₂.bnd x).1) p₂)]; exact (m₂.bnd x).2
  calc _ ≤ |a₁ * (γ₁ x / a₁ - γ₂ x / a₂)| + |γ₂ x / a₂ * (a₁ - a₂)| := abs_add_le _ _
    _ ≤ C_max * (K * (1 / 2) ^ (-κ) * Real.log (1 / ε) ^ (-κ)) +
        C_max / c_min * (κ ^ κ * Real.log (1 / ε) ^ (-κ)) := by
        rw [abs_mul, abs_mul, abs_of_pos p₁]
        exact add_le_add (mul_le_mul b₁.2 hx' (abs_nonneg _) hC.le)
          (mul_le_mul hq (ha.trans hεl) (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- **Exact data determine the conductivity, layer included** (the case `ε = 0`). -/
theorem unknown_layer_eq_3D {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) (hM₁ : 0 ≤ M₁)
    (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) {V_D V_N : Set R3} (hVD : IsOpen V_D)
    (hVN : IsOpen V_N) (hDN : ∃ p ∈ V_D ∩ V_N, IsBoxBdryPoint L p) {γ₁ γ₂ : R3 → ℝ}
    (h₁ : UnknownLayerClass X L c_min C_max M₁ M α S_H γ₁)
    (h₂ : UnknownLayerClass X L c_min C_max M₁ M α S_H γ₂)
    (hdata : LocalDtNClose hL hc_min (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N 0) : γ₁ = γ₂ := by
  obtain ⟨K, ε₀, hK, hε₀, -, H⟩ := unknown_layer_log_stability_3D hX hR hXsub hRL hL hc_min
    hc_le hM₁ hM hα hSH hVD hVN hDN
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

/-- **The class is not empty, and its layers really differ**: every constant between the bounds
belongs to it. -/
theorem unknownLayerClass_const {X : Set R3} {L c_min C_max M₁ M α S_H a : ℝ} (hc : 0 < c_min)
    (ha : c_min ≤ a ∧ a ≤ C_max) (hM₁ : 0 ≤ M₁) (hM : 0 ≤ M) :
    UnknownLayerClass X L c_min C_max M₁ M α S_H fun _ => a := by
  have hq : liouvillePotentialReal (fun _ : R3 => a) = fun _ => 0 := by
    have hpos : ∀ _ : R3, 0 < a := fun _ => hc.trans_le ha.1
    rw [← liouvillePotentialReal_div contDiff_const hpos (hc.trans_le ha.1)]
    funext x
    have h1 : realCondSqrt (fun _ : R3 => a / a) = fun _ => 1 := by
      funext y; simp [realCondSqrt, div_self (hc.trans_le ha.1).ne']
    unfold liouvillePotentialReal liouvillePotential
    rw [h1, laplacian_const]; simp
  have hF : 𝓕 (fun _ : R3 => (0 : ℂ)) = fun _ => 0 := by
    funext ζ; simp [Real.fourier_eq]
  refine ⟨contDiff_const, ⟨a, by simp [tsupport]⟩, fun _ => ha, fun x _ j => by simpa using hM₁,
    fun x => by rw [hq]; simpa using hM, ?_, ?_⟩
  · rw [hq, hF]; simp
  · rw [hq, hF]; simpa using sq_nonneg S_H

end MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D
