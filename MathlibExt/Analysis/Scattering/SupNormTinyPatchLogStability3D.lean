/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D

/-!
# Pointwise logarithmic stability of 3D Calderón from two tiny patches (AH106a, third rung)

`AnyFaceTinyPatchLogStability3D` bounds `‖γ₁ - γ₂‖_{L²(Q_L)}`. Here the same data control the
largest pointwise error, over all of `ℝ³`.

## Result

`any_face_patch_sup_log_stability_3D`: in the setting of `any_face_patch_log_stability_3D` there
are `K, ε₀ > 0`, depending only on the patches, the box and the class, such that for `ε < ε₀`

`|γ₁ x - γ₂ x| ≤ K (log (1/ε))^{-2κ/5}` for every `x`, `κ = 2α/(2α + 3)`.

`any_face_disc_sup_log_stability_3D` is the case of two discs, and
`any_face_patch_eq_3D` the limit `ε → 0`: exact data give `γ₁ = γ₂` at every point.

## Route

The gradient bound `M₁` of `AprioriClass` makes `f = γ₁ - γ₂` Lipschitz on `ℝ³` with constant
`Λ = 6 M₁` (`f` vanishes outside `X`; the proof uses `6 M₁ + 1 > 0`). If `|f x| = m`, then
`|f| ≥ m/2` on the ball of radius `m/(2Λ)` around `x`, whose volume is `(4π/3)(m/(2Λ))³`. Hence
`m⁵ ≤ 8 Λ³ ‖f‖²_{L²}` (`abs_pow_five_le_of_lipschitz`), which turns an `L²` rate `κ` into the
pointwise rate `2κ/5`.

## What is not claimed

* The exponent `2κ/5` is what the gradient bound alone gives. The class also bounds the
  potential, which was not used here and may give a larger exponent.
* The conductivities are assumed known (`= 1`) outside `B̄(0, R)`, `2R < L`, and in the a priori
  class. `K`, `ε₀` are not computed.
* A pointwise bound with one logarithm, a known collar and one common boundary portion is due to
  Alessandrini and Kim (arXiv 1202.5485, Theorem 2.5).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D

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

/-! ## From `L²` to pointwise bounds for Lipschitz functions -/

/-- **`L²` controls the values of a Lipschitz function on `ℝ³`**: `|f x|⁵ ≤ 8 Λ³ ∫ f²`. -/
theorem abs_pow_five_le_of_lipschitz {f : R3 → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hf : ∀ x y, |f x - f y| ≤ Λ * ‖x - y‖) (hint : Integrable (fun x => f x ^ 2)) (x : R3) :
    |f x| ^ 5 ≤ 8 * Λ ^ 3 * ∫ y, f y ^ 2 := by
  set m := |f x| with hm_def
  have hI : 0 ≤ ∫ y, f y ^ 2 := integral_nonneg fun y => sq_nonneg _
  rcases (abs_nonneg (f x)).eq_or_lt with h0 | h0
  · rw [hm_def, ← h0, zero_pow (by norm_num)]
    exact mul_nonneg (by positivity) hI
  have hm : 0 < m := h0
  set r := m / (2 * Λ) with hr_def
  have hr : 0 < r := by positivity
  have hlow : ∀ y ∈ ball x r, (m / 2) ^ 2 ≤ f y ^ 2 := fun y hy => by
    have h1 : ‖x - y‖ < r := by rw [← dist_eq_norm, dist_comm]; exact hy
    have h2 : |f x - f y| ≤ m / 2 := by
      refine (hf x y).trans ((mul_le_mul_of_nonneg_left h1.le hΛ.le).trans (le_of_eq ?_))
      rw [hr_def]; field_simp
    have h3 : m / 2 ≤ |f y| := by
      have := abs_sub_abs_le_abs_sub (f x) (f y)
      linarith
    rw [← sq_abs (f y)]
    exact pow_le_pow_left₀ (by positivity) h3 2
  have hvol : (volume : Measure R3).real (ball x r) = 4 * Real.pi / 3 * r ^ 3 := by
    rw [Measure.real, volume_ball_R3 x hr.le, ENNReal.toReal_ofReal (by positivity)]
  have hball : (m / 2) ^ 2 * (4 * Real.pi / 3 * r ^ 3) ≤ ∫ y, f y ^ 2 := by
    calc (m / 2) ^ 2 * (4 * Real.pi / 3 * r ^ 3) = ∫ _ in ball x r, (m / 2) ^ 2 := by
          rw [setIntegral_const, hvol, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in ball x r, f y ^ 2 :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint.integrableOn
            measurableSet_ball hlow
      _ ≤ ∫ y, f y ^ 2 :=
          setIntegral_le_integral hint (ae_of_all _ fun y => sq_nonneg _)
  have hid : 8 * Λ ^ 3 * ((m / 2) ^ 2 * (4 * Real.pi / 3 * r ^ 3)) = Real.pi / 3 * m ^ 5 := by
    rw [hr_def]; field_simp; ring
  have h5 : m ^ 5 ≤ Real.pi / 3 * m ^ 5 := by
    have : 1 ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
    exact le_mul_of_one_le_left (by positivity) this
  calc m ^ 5 ≤ Real.pi / 3 * m ^ 5 := h5
    _ = 8 * Λ ^ 3 * ((m / 2) ^ 2 * (4 * Real.pi / 3 * r ^ 3)) := hid.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hball (by positivity)

/-- The same bound with the fifth root taken: `|f x| ≤ (8 Λ³)^{1/5} ‖f‖_{L²}^{2/5}`. -/
theorem abs_le_of_lipschitz_of_sqrt_le {f : R3 → ℝ} {Λ B : ℝ} (hΛ : 0 < Λ)
    (hf : ∀ x y, |f x - f y| ≤ Λ * ‖x - y‖) (hint : Integrable (fun x => f x ^ 2))
    (hB : Real.sqrt (∫ y, f y ^ 2) ≤ B) (x : R3) :
    |f x| ≤ (8 * Λ ^ 3) ^ (1 / 5 : ℝ) * B ^ (2 / 5 : ℝ) := by
  have hI : 0 ≤ ∫ y, f y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  have hIB : ∫ y, f y ^ 2 ≤ B ^ 2 := by
    rw [← Real.sq_sqrt hI]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hB 2
  have h8 : 0 ≤ 8 * Λ ^ 3 := by positivity
  have h1 : |f x| ^ 5 ≤ 8 * Λ ^ 3 * B ^ 2 :=
    (abs_pow_five_le_of_lipschitz hΛ hf hint x).trans (mul_le_mul_of_nonneg_left hIB h8)
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have e1 : (|f x| ^ 5) ^ (1 / 5 : ℝ) = |f x| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
  have e2 : (B ^ 2) ^ (1 / 5 : ℝ) = B ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]; norm_num
  rwa [Real.mul_rpow h8 (sq_nonneg B), e1, e2] at h2

/-! ## The difference of two conductivities of the class -/

section Class

variable {X : Set R3} {R L c_min C_max M₁ M α S_H : ℝ}

theorem norm_fderiv_le_of_coord {γ : R3 → ℝ} {x : R3} (hM₁ : 0 ≤ M₁)
    (h : ∀ j : Fin 3, |fderiv ℝ γ x (b3 j)| ≤ M₁) : ‖fderiv ℝ γ x‖ ≤ 3 * M₁ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : fderiv ℝ γ x v = ∑ j : Fin 3, ⟪b3 j, v⟫ * fderiv ℝ γ x (b3 j) := by
    conv_lhs => rw [← b3.sum_repr' v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  rw [hv]
  refine (norm_sum_le _ _).trans ?_
  have hj : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      ‖⟪b3 j, v⟫ * fderiv ℝ γ x (b3 j)‖ ≤ ‖v‖ * M₁ := fun j _ => by
    rw [norm_mul]
    refine mul_le_mul ?_ (h j) (norm_nonneg _) (norm_nonneg _)
    have := norm_inner_le_norm (𝕜 := ℝ) (b3 j) v
    rwa [b3.norm_eq_one, one_mul] at this
  refine (Finset.sum_le_sum hj).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- The gradient bound on the box is a global one, since `γ = 1` off `X`. -/
theorem AprioriClass.norm_fderiv_le {γ : R3 → ℝ}
    (h : AprioriClass X L c_min C_max M₁ M α S_H γ) (hM₁ : 0 ≤ M₁)
    (hXsub : X ⊆ closedBall (0 : R3) R) (hRL : 2 * R < L) (x : R3) :
    ‖fderiv ℝ γ x‖ ≤ 3 * M₁ := by
  by_cases hx : x ∈ X
  · exact norm_fderiv_le_of_coord hM₁
      (h.grad x (closedBall_subset_boxSetND hRL b3 (hXsub hx)))
  · have h1 : fderiv ℝ (fun y => γ y - 1) x = 0 :=
      fderiv_of_notMem_tsupport (𝕜 := ℝ) fun hx' => hx (h.supp hx')
    rw [fderiv_sub_const] at h1
    rw [h1, norm_zero]; positivity

theorem AprioriClass.abs_sub_le {γ : R3 → ℝ}
    (h : AprioriClass X L c_min C_max M₁ M α S_H γ) (hM₁ : 0 ≤ M₁)
    (hXsub : X ⊆ closedBall (0 : R3) R) (hRL : 2 * R < L) (x y : R3) :
    |γ x - γ y| ≤ 3 * M₁ * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => h.contDiff.differentiable (by norm_num) z)
    (fun z _ => AprioriClass.norm_fderiv_le h hM₁ hXsub hRL z) (mem_univ y) (mem_univ x)

theorem AprioriClass.eq_one {γ : R3 → ℝ} (h : AprioriClass X L c_min C_max M₁ M α S_H γ)
    {x : R3} (hx : x ∉ X) : γ x = 1 := by
  by_contra hne
  exact hx (h.supp (subset_tsupport _ (sub_ne_zero.2 hne)))

/-- **Pointwise error from the `L²(Q_L)` error** for two conductivities of the class. -/
theorem abs_sub_le_of_sqrt_le {γ₁ γ₂ : R3 → ℝ}
    (h₁ : AprioriClass X L c_min C_max M₁ M α S_H γ₁)
    (h₂ : AprioriClass X L c_min C_max M₁ M α S_H γ₂) (hM₁ : 0 ≤ M₁)
    (hXsub : X ⊆ closedBall (0 : R3) R) (hRL : 2 * R < L) {B : ℝ}
    (hB : Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤ B) (x : R3) :
    |γ₁ x - γ₂ x| ≤ (8 * (6 * M₁ + 1) ^ 3) ^ (1 / 5 : ℝ) * B ^ (2 / 5 : ℝ) := by
  have hzero : ∀ y, y ∉ closedBall (0 : R3) R → (γ₁ y - γ₂ y) ^ 2 = 0 := fun y hy => by
    rw [AprioriClass.eq_one h₁ fun h => hy (hXsub h),
      AprioriClass.eq_one h₂ fun h => hy (hXsub h)]
    ring
  have hcont : Continuous fun y => (γ₁ y - γ₂ y) ^ 2 :=
    (h₁.contDiff.continuous.sub h₂.contDiff.continuous).pow 2
  have hint : Integrable fun y => (γ₁ y - γ₂ y) ^ 2 :=
    hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) hzero)
  have hbox : ∫ y in boxSetND b3 L, (γ₁ y - γ₂ y) ^ 2 = ∫ y, (γ₁ y - γ₂ y) ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      hzero y fun h => hy (closedBall_subset_boxSetND hRL b3 h)
  rw [hbox] at hB
  refine abs_le_of_lipschitz_of_sqrt_le (f := fun y => γ₁ y - γ₂ y) (by positivity)
    (fun y z => ?_) hint hB x
  have e1 := AprioriClass.abs_sub_le h₁ hM₁ hXsub hRL y z
  have e2 := AprioriClass.abs_sub_le h₂ hM₁ hXsub hRL y z
  have e3 : γ₁ y - γ₂ y - (γ₁ z - γ₂ z) = (γ₁ y - γ₁ z) - (γ₂ y - γ₂ z) := by ring
  rw [e3]
  refine (abs_sub _ _).trans ?_
  nlinarith [norm_nonneg (y - z)]

end Class

/-! ## Pointwise stability -/

/-- **Pointwise logarithmic stability of 3D Calderón from two arbitrarily small patches on any
faces (AH106a, third rung).** In the setting of `any_face_patch_log_stability_3D` (open sets
`V_D`, `V_N`, each containing a point of the boundary of the box, possibly disjoint and on
different faces), there are `K` and `ε₀ > 0`, depending only on the patches, the box and the a
priori class, such that data `ε`-close, `ε < ε₀`, give at **every** point `x`

`|γ₁ x - γ₂ x| ≤ K (log (1/ε))^{-2κ/5}`, `κ = 2α/(2α+3)`.

The conductivities are known (`= 1`) outside `B̄(0, R)`, `2R < L`. -/
theorem any_face_patch_sup_log_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) (hM₁ : 0 ≤ M₁)
    (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) {V_D V_N : Set R3} (hVD : IsOpen V_D)
    (hVN : IsOpen V_N) (hD : ∃ p ∈ V_D, IsBoxBdryPoint L p)
    (hN : ∃ p ∈ V_N, IsBoxBdryPoint L p) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ (γ₁ γ₂ : R3 → ℝ)
      (h₁ : AprioriClass X L c_min C_max M₁ M α S_H γ₁)
      (h₂ : AprioriClass X L c_min C_max M₁ M α S_H γ₂) (ε : ℝ), 0 < ε → ε < ε₀ →
      LocalDtNClose hL hc_min (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N ε →
      ∀ x, |γ₁ x - γ₂ x| ≤ K * Real.log (1 / ε) ^ (-(2 / 5 * (2 * α / (2 * α + 3)))) := by
  obtain ⟨K, ε₀, hK, hε₀, hε₀1, H⟩ := any_face_patch_log_stability_3D hX hR hXsub hRL hL hc_min
    hc_le hM₁ hM hα hSH hVD hVN hD hN
  refine ⟨(8 * (6 * M₁ + 1) ^ 3) ^ (1 / 5 : ℝ) * K ^ (2 / 5 : ℝ), ε₀, by positivity, hε₀, hε₀1,
    fun γ₁ γ₂ h₁ h₂ ε hε hlt hdata x => ?_⟩
  have hl : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε (hlt.trans_le hε₀1))
  refine (abs_sub_le_of_sqrt_le h₁ h₂ hM₁ hXsub hRL (H γ₁ γ₂ h₁ h₂ ε hε hlt hdata) x).trans
    (le_of_eq ?_)
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg hl.le _), ← Real.rpow_mul hl.le, mul_assoc]
  congr 3
  ring

/-- **Two discs on any two faces**, pointwise bound. -/
theorem any_face_disc_sup_log_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) (hM₁ : 0 ≤ M₁)
    (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) {p q : R3} {s : ℝ} (hs : 0 < s)
    (hp : IsBoxBdryPoint L p) (hq : IsBoxBdryPoint L q) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ (γ₁ γ₂ : R3 → ℝ)
      (h₁ : AprioriClass X L c_min C_max M₁ M α S_H γ₁)
      (h₂ : AprioriClass X L c_min C_max M₁ M α S_H γ₂) (ε : ℝ), 0 < ε → ε < ε₀ →
      LocalDtNClose hL hc_min (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) (ball p s) (ball q s) ε →
      ∀ x, |γ₁ x - γ₂ x| ≤ K * Real.log (1 / ε) ^ (-(2 / 5 * (2 * α / (2 * α + 3)))) :=
  any_face_patch_sup_log_stability_3D hX hR hXsub hRL hL hc_min hc_le hM₁ hM hα hSH isOpen_ball
    isOpen_ball ⟨p, mem_ball_self hs, hp⟩ ⟨q, mem_ball_self hs, hq⟩

/-- **Exact data determine the conductivity at every point** (the case `ε = 0`). -/
theorem any_face_patch_eq_3D {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) (hM₁ : 0 ≤ M₁)
    (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) {V_D V_N : Set R3} (hVD : IsOpen V_D)
    (hVN : IsOpen V_N) (hD : ∃ p ∈ V_D, IsBoxBdryPoint L p)
    (hN : ∃ p ∈ V_N, IsBoxBdryPoint L p) {γ₁ γ₂ : R3 → ℝ}
    (h₁ : AprioriClass X L c_min C_max M₁ M α S_H γ₁)
    (h₂ : AprioriClass X L c_min C_max M₁ M α S_H γ₂)
    (hdata : LocalDtNClose hL hc_min (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N 0) : γ₁ = γ₂ := by
  have h0 := any_face_patch_uniqueness_3D hX hR hXsub hRL hL hc_min hc_le hM₁ hM hα hSH hVD hVN
    hD hN h₁ h₂ hdata
  funext x
  have := abs_sub_le_of_sqrt_le h₁ h₂ hM₁ hXsub hRL h0.le x
  rw [Real.zero_rpow (by norm_num), mul_zero] at this
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))

end MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D
