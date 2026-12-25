/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D

/-!
# The boundary gradient from two overlapping tiny patches (AH106a, sixth rung)

The fourth rung recovers the boundary values of a continuous conductivity where the input patch
and the output patch overlap. Here the gradient is recovered there as well, with a Hölder rate and
no known layer.

## Results

* `boundary_gradient_sub_le`: let `γ₁`, `γ₂` have values in `[c, C]` and, on the closed box, a
  gradient bounded by `Λ` and `β`-Hölder with constant `M`, `0 < β ≤ 1` (`HolderGradient`). If the
  local data on `V_D`, `V_N` are `ε`-close, `ε ≤ 1`, then `‖∇γ₁ p - ∇γ₂ p‖ ≤ K ε^{β/(1+β)}` at every
  boundary point `p ∈ V_D ∩ V_N`, edges and corners included. `K` depends on `p`, the patches, the
  box and the constants, not on `γ₁`, `γ₂`, `ε`. For a Lipschitz gradient the rate is `√ε`.
* `boundary_jet_eq`: exact data determine the value and the gradient at `p`.
* `affine_layer_sub_le`: if `√γ₁`, `√γ₂` are affine, with unknown and possibly different
  coefficients, on an open set `S` containing one such `p`, then `|γ₁ - γ₂| ≤ K ε^{β/(1+β)}` on all
  of `S` in the closed box. `affine_layer_witness` is an example that is not constant.

## Route

1. *Dipole inputs* (`exists_dipole_input`). `Φ x = ⟪x - y, ν⟫ / ‖x - y‖³`, with the pole `y`
   outside the box at distance `t` from `p`, is harmonic in the box and `|∇Φ| ~ ‖x - y‖⁻³`. The
   input `G` is `Φ` times a cutoff. For the potential `1/‖x - y‖` of the fourth rung the energy
   weighted by the distance to the face grows only like `log (1/t)`; for the dipole it grows like
   `t⁻²`, a full power of `t` above the errors (`exists_concentrated_input`).
2. *The pairing* (`pairing_energy_le`): `⟨Λ_γ G, G⟩ = ∫ γ |∇G|² + O(t⁻¹)`.
3. *Expansion at the face* (`face_expansion`): `f = γ₁ - γ₂` is at most `ε` on the face in the
   overlap, so `f = -(∂_ν f)(p) · dist + O(ε + ‖x - p‖^{1+β})`. Integrating against `|∇G|²` gives
   `|∂_ν f p| ≤ C (ε/t + t^β)`, and `t = t₀ ε^{1/(1+β)}` balances the two (`final_arith`).
4. *Tangential derivatives* (`tangential_deriv_le`) follow from `|f| ≤ ε` on the face by
   interpolation. At an edge every direction is tangential to one of the faces.

## What is not claimed

* The patches must share a boundary point, and only what is visible at that point is recovered. In
  the interior nothing is claimed beyond the layer `S`.
* The a priori bound on the Hölder norm of the gradient is a hypothesis.
* Hölder stability of boundary derivatives of every order from local data, on Lipschitz domains and
  for one-parameter anisotropic families, is due to Alessandrini and Gaburro (arXiv 0807.0848,
  Theorem 2.4), by singular solutions of the same type. Only the first order in a box is done here.
* `K` is not computed.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D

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


/-! ## The dipole potential -/

/-- The dipole `x ↦ ⟪x - y, ν⟫ / ‖x - y‖³`, that is minus the derivative of `1/‖x - y‖` along
`ν`. -/
def dipole (y ν x : R3) : ℝ := ⟪x - y, ν⟫ * (‖x - y‖⁻¹) ^ 3

theorem hasFDerivAt_inv_norm {y x : R3} (h : x ≠ y) :
    HasFDerivAt (fun z : R3 => ‖z - y‖⁻¹) (-(‖x - y‖⁻¹) ^ 3 • innerSL ℝ (x - y)) x := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have h1 : HasFDerivAt (fun z : R3 => ‖z - y‖ ^ 2) (2 • innerSL ℝ (x - y)) x := by
    have := ((hasFDerivAt_id x).sub_const y).norm_sq
    simpa using this
  have h2 := h1.sqrt (by positivity)
  have h3 : (fun z : R3 => √(‖z - y‖ ^ 2)) = fun z => ‖z - y‖ := by
    funext z; rw [Real.sqrt_sq (norm_nonneg _)]
  rw [h3, Real.sqrt_sq hr.le] at h2
  have h4 := (hasDerivAt_inv hr.ne').comp_hasFDerivAt x h2
  refine h4.congr_fderiv ?_
  ext v
  simp
  field_simp

theorem hasFDerivAt_dipole {y ν x : R3} (h : x ≠ y) :
    HasFDerivAt (dipole y ν) (innerSL ℝ ((‖x - y‖⁻¹) ^ 3 • ν -
      (3 * ⟪x - y, ν⟫ * (‖x - y‖⁻¹) ^ 5) • (x - y))) x := by
  have h1 : HasFDerivAt (fun z : R3 => ⟪z - y, ν⟫) (innerSL ℝ ν) x := by
    have h0 := ((innerSL ℝ ν).hasFDerivAt (x := x - y)).comp x ((hasFDerivAt_id x).sub_const y)
    refine (h0.congr_fderiv (by ext v; simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    simp [real_inner_comm]
  refine (h1.mul ((hasFDerivAt_inv_norm h).pow 3)).congr_fderiv ?_
  ext v
  simp [inner_sub_left]
  ring

theorem contDiffAt_dipole {y ν x : R3} (h : x ≠ y) : ContDiffAt ℝ ∞ (dipole y ν) x := by
  have hne : x - y ≠ 0 := sub_ne_zero.2 h
  exact ((contDiffAt_id.sub contDiffAt_const).inner ℝ contDiffAt_const).mul
    ((((contDiffAt_id.sub contDiffAt_const).norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).pow 3)

/-- The gradient of the dipole has size between `‖x - y‖⁻³` and `2 ‖x - y‖⁻³`. -/
theorem norm_fderiv_dipole {y ν x : R3} (hν : ‖ν‖ = 1) (h : x ≠ y) :
    (‖x - y‖⁻¹) ^ 3 ≤ ‖fderiv ℝ (dipole y ν) x‖ ∧
      ‖fderiv ℝ (dipole y ν) x‖ ≤ 2 * (‖x - y‖⁻¹) ^ 3 := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  rw [(hasFDerivAt_dipole h).fderiv, innerSL_apply_norm]
  set r := ‖x - y‖ with hr_def
  set s := ⟪x - y, ν⟫ with hs_def
  have hs : s ^ 2 ≤ r ^ 2 := by
    have := abs_real_inner_le_norm (x - y) ν
    rw [hν, mul_one] at this
    exact sq_le_sq' (by linarith [(abs_le.1 this).1]) (abs_le.1 this).2
  have e : ‖(r⁻¹) ^ 3 • ν - (3 * s * (r⁻¹) ^ 5) • (x - y)‖ ^ 2 =
      ((r⁻¹) ^ 3) ^ 2 + 3 * s ^ 2 * (r⁻¹) ^ 8 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, hν, inner_smul_left, inner_smul_right,
      real_inner_comm, ← hs_def, ← hr_def, mul_pow ‖_‖ r, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_one, sq_abs, sq_abs]
    simp only [conj_trivial]
    field_simp
    ring
  have h8 : 3 * s ^ 2 * (r⁻¹) ^ 8 ≤ 3 * ((r⁻¹) ^ 3) ^ 2 := by
    calc _ ≤ 3 * r ^ 2 * (r⁻¹) ^ 8 := by gcongr
      _ = _ := by field_simp
  constructor
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [e]; linarith [show 0 ≤ 3 * s ^ 2 * (r⁻¹) ^ 8 by positivity]
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [e, mul_pow]; linarith

/-- Second derivatives commute. -/
theorem fderiv_apply_comm {g : R3 → ℝ} {x : R3} (hg : ContDiffAt ℝ 2 g x) (a b : R3) :
    fderiv ℝ (fun z => fderiv ℝ g z b) x a = fderiv ℝ (fun z => fderiv ℝ g z a) x b := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hd (differentiableAt_const b), fderiv_clm_apply hd
    (differentiableAt_const a)]
  simpa using (hg.isSymmSndFDerivAt (by simp)).eq a b

theorem dipole_eq {y ν x : R3} (h : x ≠ y) :
    dipole y ν x = -fderiv ℝ (greenHarmonic3D y) x ν := by
  have h1 : fderiv ℝ (greenHarmonic3D y) x = -(‖x - y‖⁻¹) ^ 3 • innerSL ℝ (x - y) :=
    (hasFDerivAt_inv_norm h).fderiv
  rw [h1]; simp [dipole, inner_sub_left]; ring

/-- The dipole is harmonic away from its pole. -/
theorem dipole_harmonic {y ν x : R3} (h : x ≠ y) :
    ∑ j : Fin 3, gradVec (fun z => gradVec (dipole y ν) z j) x j = 0 := by
  set Ψ := greenHarmonic3D y with hΨ
  have hne : ∀ᶠ z in 𝓝 x, z ≠ y := isOpen_ne.mem_nhds h
  have hs : ∀ z, z ≠ y → ContDiffAt ℝ ∞ Ψ z := fun z hz => by
    have hz' : z - y ≠ 0 := sub_ne_zero.2 hz
    exact ((contDiffAt_id.sub contDiffAt_const).norm ℝ hz').inv (norm_ne_zero_iff.2 hz')
  have hsd : ∀ (z a : R3), z ≠ y → ContDiffAt ℝ ∞ (fun w => fderiv ℝ Ψ w a) z := fun z a hz =>
    ((hs z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hj : ∀ a : R3, fderiv ℝ (fun z => fderiv ℝ (dipole y ν) z a) x a =
      -fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ Ψ w a) z a) x ν := fun a => by
    have e1 : (fun z => fderiv ℝ (dipole y ν) z a) =ᶠ[𝓝 x]
        fun z => -fderiv ℝ (fun w => fderiv ℝ Ψ w a) z ν := by
      filter_upwards [hne.eventually_nhds] with z hz
      have e2 : dipole y ν =ᶠ[𝓝 z] fun w => -fderiv ℝ Ψ w ν := by
        filter_upwards [hz] with w hw using dipole_eq hw
      rw [e2.fderiv_eq, fderiv_fun_neg, neg_apply,
        fderiv_apply_comm ((hs z hz.self_of_nhds).of_le (by simp)) a ν]
    rw [e1.fderiv_eq, fderiv_fun_neg, neg_apply,
      fderiv_apply_comm ((hsd x a h).of_le (by simp)) a ν]
  have hsum : (fun z => ∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ Ψ w
      (RoughCalderonUnrestricted3D.b3 j)) z (RoughCalderonUnrestricted3D.b3 j)) =ᶠ[𝓝 x]
      fun _ => 0 := by
    filter_upwards [hne] with z hz using laplacian_greenHarmonic3D_eq_zero hz
  have hdj : ∀ j ∈ (Finset.univ : Finset (Fin 3)), DifferentiableAt ℝ (fun z => fderiv ℝ
      (fun w => fderiv ℝ Ψ w (RoughCalderonUnrestricted3D.b3 j)) z
        (RoughCalderonUnrestricted3D.b3 j)) x := fun j _ =>
    (((hsd x _ h).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have h0 := congrArg (fun l : R3 →L[ℝ] ℝ => l ν) hsum.fderiv_eq
  rw [fderiv_fun_sum hdj] at h0
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, sum_apply] at h0
  have : ∀ j : Fin 3, gradVec (fun z => gradVec (dipole y ν) z j) x j =
      -fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ Ψ w (RoughCalderonUnrestricted3D.b3 j)) z
        (RoughCalderonUnrestricted3D.b3 j)) x ν := fun j => by
    rw [← hj]
    simp [gradVec, RoughCalderonUnrestricted3D.b3, EuclideanSpace.basisFun_apply]
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_neg_distrib, h0, neg_zero]

/-! ## Dipole inputs on a patch -/

theorem mem_box_coord {L : ℝ} {x : R3} :
    x ∈ boxSetND b3 L ↔ ∀ a, -(L / 2) < x a ∧ x a ≤ L / 2 := by
  simp only [boxSetND, mem_ofPred_eq, b3, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, map_one, one_mul, mem_Ioc, neg_div]

/-- **Dipole inputs.** At a point `p` of an open face, inside the open set `V`, there are smooth
`G` living on the patch `V` that differ from a function `Φ` harmonic in the box by a function with
bounded gradient, and whose gradient is of size `‖x - y‖⁻³`, with the pole `y` outside the box at
distance `t` from `p`. The constant `K` does not depend on `t`. -/
theorem exists_dipole_input {L : ℝ} {V : Set R3} (hV : IsOpen V) {p : R3}
    (hpV : p ∈ V) (k : Fin 3) {σ : ℝ} (hσ : |σ| = 1) (hpk : p k = σ * (L / 2))
    (hpo : ∀ a, a ≠ k → |p a| < L / 2) (hL : 0 < L) :
    ∃ K t₀ r₀ : ℝ, 0 < K ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 < r₀ ∧ ball p r₀ ⊆ V ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∃ (G Φ : R3 → ℝ) (y : R3), ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ Φ ∧ VanishesOffPatch L V G ∧
      (∀ x ∈ boxSetND b3 L, ∑ j : Fin 3, gradVec (fun z => gradVec Φ z j) x j = 0) ∧
      (∀ x ∈ boxSetND b3 L, ‖fderiv ℝ Φ x - fderiv ℝ G x‖ ≤ K) ∧
      (∀ x ∈ boxSetND b3 L, t ≤ ‖x - y‖ ∧ ‖x - p‖ ≤ 2 * ‖x - y‖ ∧
        ‖fderiv ℝ G x‖ ≤ K * (‖x - y‖⁻¹) ^ 3 ∧ |G x| ≤ K * (‖x - y‖⁻¹) ^ 3) ∧
      (∀ x, r₀ ≤ ‖x - p‖ → fderiv ℝ G x = 0) ∧
      closedBall (p - (2 * t) • (σ • EuclideanSpace.single k (1 : ℝ))) t ⊆ boxSetND b3 L ∧
      ∀ x ∈ closedBall (p - (2 * t) • (σ • EuclideanSpace.single k (1 : ℝ))) t,
        (‖x - y‖⁻¹) ^ 3 ≤ ‖fderiv ℝ G x‖ ∧ ‖x - y‖ ≤ 4 * t := by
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
  set R := r / 2 + 1 with hR_def
  have hR : 0 < R := by linarith
  set K₁ := 2 + M * R with hK₁_def
  have hK₁ : 0 < K₁ := by positivity
  refine ⟨K₁ + R + (K₁ + 2) * (2 / ρ) ^ 3, min s 1, 3 / 4 * r, by positivity, by positivity,
    min_le_right _ _, by linarith, (ball_subset_ball (by linarith)).trans hball,
    fun t ht htt => ?_⟩
  have hts : t ≤ s := htt.trans (min_le_left _ _)
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  set ν : R3 := σ • EuclideanSpace.single k (1 : ℝ) with hν_def
  have hν : ‖ν‖ = 1 := by simp [ν, norm_smul, hσ]
  have hνk : ν k = σ := by simp [ν]
  have hνa : ∀ a, a ≠ k → ν a = 0 := fun a ha => by simp [ν, ha]
  set y : R3 := p + t • ν with hy
  have hyt : ∀ x ∈ boxSetND b3 L, t ≤ ‖x - y‖ := fun x hx => by
    have h1 := PiLp.norm_apply_le (x - y) k
    have h2 : (x - y) k = x k - σ * (L / 2) - t * σ := by simp [hy, hνk, hpk]; ring
    have h3 : t ≤ -(σ * (x - y) k) := by
      have h4 : σ * x k ≤ L / 2 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hσ, one_mul, abs_le]
        exact ⟨(mem_box_coord.1 hx k).1.le, (mem_box_coord.1 hx k).2⟩
      have : σ * (x - y) k = σ * x k - (σ * σ) * (L / 2) - t * (σ * σ) := by rw [h2]; ring
      rw [this, hσ2]; linarith
    refine h3.trans ((neg_le_abs _).trans ?_)
    rw [abs_mul, hσ, one_mul]; exact h1
  have hyp : ‖p - y‖ = t := by
    rw [hy, sub_add_cancel_left, norm_neg, norm_smul, hν, mul_one, Real.norm_eq_abs,
      abs_of_pos ht]
  have hxp : ∀ x, ‖x - p‖ ≤ ‖x - y‖ + t := fun x => by
    have := norm_sub_le_norm_sub_add_norm_sub x y p
    rwa [norm_sub_rev y p, hyp] at this
  have hxyp : ∀ x, ‖x - y‖ ≤ ‖x - p‖ + t := fun x => by
    have := norm_sub_le_norm_sub_add_norm_sub x p y
    rwa [hyp] at this
  have hfar : ∀ x ∈ boxSetND b3 L, ρ ≤ ‖x - p‖ → ‖x - y‖⁻¹ ≤ 2 / ρ := by
    intro x hx hx'
    rw [show 2 / ρ = (ρ / 2)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by linarith) (by linarith [hyt x hx, hxp x])
  -- the pole removed by a bump that is zero near the box
  let β : ContDiffBump y := ⟨t / 4, t / 2, by linarith, by linarith⟩
  let Φ : R3 → ℝ := fun x => (1 - β x) * dipole y ν x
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
    · exact (contDiffAt_const.sub β.contDiff.contDiffAt).mul (contDiffAt_dipole hx)
  have hΦeq : ∀ x ∈ boxSetND b3 L, Φ =ᶠ[𝓝 x] dipole y ν := fun x hx => by
    have hd : t / 2 < dist x y := by rw [dist_eq_norm]; linarith [hyt x hx]
    filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hd]
      with u hu
    have : β u = 0 := β.zero_of_le_dist (le_of_lt hu)
    simp [Φ, this]
  have hxy : ∀ x ∈ boxSetND b3 L, x ≠ y := fun x hx h => by
    have := hyt x hx; rw [h, sub_self, norm_zero] at this; linarith
  let G : R3 → ℝ := fun x => χ x * Φ x
  have hG : ContDiff ℝ ∞ G := hχ.mul hΦ
  have hΦd : ∀ x ∈ boxSetND b3 L, (‖x - y‖⁻¹) ^ 3 ≤ ‖fderiv ℝ Φ x‖ ∧
      ‖fderiv ℝ Φ x‖ ≤ 2 * (‖x - y‖⁻¹) ^ 3 := fun x hx => by
    rw [(hΦeq x hx).fderiv_eq]; exact norm_fderiv_dipole hν (hxy x hx)
  have hΦv : ∀ x ∈ boxSetND b3 L, |Φ x| ≤ ‖x - y‖ * (‖x - y‖⁻¹) ^ 3 := fun x hx => by
    rw [(hΦeq x hx).self_of_nhds, dipole, abs_mul, abs_of_nonneg (a := _ ^ 3) (by positivity)]
    gcongr
    simpa [hν] using abs_real_inner_le_norm (x - y) ν
  -- `G = Φ` close to `p`, `G = 0` far from `p`
  have hin : ∀ x, ‖x - p‖ < ρ → G =ᶠ[𝓝 x] Φ := fun x hx => by
    have hx' : x ∈ ball p ρ := by rwa [mem_ball, dist_eq_norm]
    filter_upwards [isOpen_ball.mem_nhds hx'] with u hu
    have : χ u = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hu)
    simp [G, this]
  have hout : ∀ x, r / 2 < ‖x - p‖ → G =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    have hd : r / 2 < dist x p := by rwa [dist_eq_norm]
    filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hd]
      with u hu
    have : χ u = 0 := χ.zero_of_le_dist (le_of_lt hu)
    simp [G, this]
  have hGv : ∀ x ∈ boxSetND b3 L, |G x| ≤ R * (‖x - y‖⁻¹) ^ 3 := fun x hx => by
    rcases lt_or_ge (r / 2) ‖x - p‖ with h | h
    · rw [(hout x h).self_of_nhds, abs_zero]; positivity
    · have h1 : |G x| = χ x * |Φ x| := by simp only [G, abs_mul, abs_of_nonneg χ.nonneg]
      rw [h1]
      refine (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans ((hΦv x hx).trans ?_)
      gcongr
      linarith [hxyp x]
  have hGd : ∀ x ∈ boxSetND b3 L, ‖fderiv ℝ G x‖ ≤ K₁ * (‖x - y‖⁻¹) ^ 3 := fun x hx => by
    rcases lt_or_ge (r / 2) ‖x - p‖ with h | h
    · rw [(hout x h).fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]; positivity
    · have h1 : fderiv ℝ G x = χ x • fderiv ℝ Φ x + Φ x • fderiv ℝ χ x :=
        ((hχ.differentiable (by simp) x).hasFDerivAt.mul
          (hΦ.differentiable (by simp) x).hasFDerivAt).fderiv
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg χ.nonneg,
        hK₁_def, add_mul]
      refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hΦd x hx).2) ?_
      have h2 : |Φ x| ≤ R * (‖x - y‖⁻¹) ^ 3 := by
        refine (hΦv x hx).trans ?_
        gcongr
        linarith [hxyp x]
      calc _ ≤ (R * (‖x - y‖⁻¹) ^ 3) * M := mul_le_mul h2 (hM x) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hnn : ∀ x : R3, 0 ≤ (‖x - y‖⁻¹) ^ 3 := fun x => by positivity
  have hρ3 : 0 ≤ (K₁ + 2) * (2 / ρ) ^ 3 := by positivity
  refine ⟨G, Φ, y, hG, hΦ, ?_, ?_, ?_, fun x hx => ⟨hyt x hx, by linarith [hxp x, hyt x hx],
    (hGd x hx).trans ?_, (hGv x hx).trans ?_⟩, fun x hx => ?_, ?_⟩
  · intro x _ _ hxV
    have : χ x = 0 := χ.zero_of_le_dist (by
      by_contra h
      refine hxV (hball ?_)
      rw [mem_ball]
      have : dist x p < r / 2 := not_le.1 h
      linarith)
    simp [G, this]
  · intro x hx
    rw [← dipole_harmonic (ν := ν) (hxy x hx)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (fun z => gradVec Φ z j) =ᶠ[𝓝 x] fun u => gradVec (dipole y ν) u j := by
      filter_upwards [(hΦeq x hx).fderiv (𝕜 := ℝ)] with u hu
      have hu' : fderiv ℝ Φ u = fderiv ℝ (dipole y ν) u := hu
      simp [gradVec, hu']
    change fderiv ℝ (fun z => gradVec Φ z j) x _ = fderiv ℝ (fun z => gradVec _ z j) x _
    rw [h1.fderiv_eq]
  · intro x hx
    rcases lt_or_ge ‖x - p‖ ρ with h | h
    · rw [(hin x h).fderiv_eq, sub_self, norm_zero]; positivity
    · have h1 : (‖x - y‖⁻¹) ^ 3 ≤ (2 / ρ) ^ 3 :=
        pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) (hfar x hx h) 3
      have h2 := hGd x hx
      have h3 := (hΦd x hx).2
      have h4 : (K₁ + 2) * (‖x - y‖⁻¹) ^ 3 ≤ (K₁ + 2) * (2 / ρ) ^ 3 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      refine (norm_sub_le _ _).trans ?_
      linarith
  · exact mul_le_mul_of_nonneg_right (by linarith) (hnn x)
  · exact mul_le_mul_of_nonneg_right (by linarith) (hnn x)
  · rw [(hout x (by linarith)).fderiv_eq]; simp
  · have hsub : closedBall (p - (2 * t) • ν) t ⊆ boxSetND b3 L := by
      intro x hx
      rw [mem_box_coord]
      intro a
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
    refine ⟨hsub, fun x hx => ?_⟩
    have hx3 : ‖x - p‖ ≤ 3 * t := by
      have hx' := hx
      rw [mem_closedBall, dist_eq_norm] at hx'
      have h1 : x - p = (x - (p - (2 * t) • ν)) - (2 * t) • ν := by abel
      rw [h1]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hν, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    refine ⟨?_, by linarith [hxyp x]⟩
    rw [(hin x (by linarith)).fderiv_eq]
    exact (hΦd x (hsub hx)).1

/-! ## The weighted energies of a dipole input -/

/-- `∫ ‖x - y‖⁻⁴` over the box is at most `J / t` if the box is at distance `t` from `y`. -/
theorem exists_inv_four_bound (L : ℝ) : ∃ J : ℝ, 0 < J ∧ ∀ (t : ℝ) (y : R3), 0 < t →
    (∀ x ∈ boxSetND b3 L, t ≤ ‖x - y‖) →
    IntegrableOn (fun x => (‖x - y‖⁻¹) ^ 4) (boxSetND b3 L) ∧
      ∫ x in boxSetND b3 L, (‖x - y‖⁻¹) ^ 4 ≤ J / t := by
  set φ : R3 → ℝ := fun x => (1 + ‖x‖) ^ (-4 : ℝ) with hφ_def
  have hφ : Integrable φ := integrable_one_add_norm (by simp; norm_num)
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => by positivity
  refine ⟨16 * (∫ x, φ x) + 1, by linarith [integral_nonneg (μ := volume) (f := φ) hφ0],
    fun t y ht hy => ?_⟩
  set g : R3 → ℝ := fun x => 16 * (t⁻¹) ^ 4 * φ (t⁻¹ • (x - y)) with hg_def
  have hg : Integrable g := by
    have h1 : Integrable fun x => φ (t⁻¹ • x) := hφ.comp_smul (inv_ne_zero ht.ne')
    exact (h1.comp_sub_right y).const_mul _
  have hgi : ∫ x, g x = 16 * (∫ x, φ x) / t := by
    rw [hg_def, integral_const_mul, integral_sub_right_eq_self (fun x => φ (t⁻¹ • x)) y,
      Measure.integral_comp_smul]
    have : Module.finrank ℝ R3 = 3 := by simp
    rw [this, smul_eq_mul, abs_of_pos (by positivity)]
    field_simp
  have hle : ∀ x ∈ boxSetND b3 L, (‖x - y‖⁻¹) ^ 4 ≤ g x := fun x hx => by
    have h1 := hy x hx
    have hr : 0 < ‖x - y‖ := ht.trans_le h1
    have e : g x = (2 * (t + ‖x - y‖)⁻¹) ^ 4 := by
      simp only [hg_def, hφ_def]
      rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht]
      field_simp
      norm_num
    rw [e]
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hr (by positivity)]
    linarith
  have hm : AEStronglyMeasurable (fun x => (‖x - y‖⁻¹) ^ 4)
      (volume.restrict (boxSetND b3 L)) :=
    (((measurable_id.sub_const y).norm.inv).pow_const 4).aestronglyMeasurable
  have hint : IntegrableOn (fun x => (‖x - y‖⁻¹) ^ 4) (boxSetND b3 L) := by
    refine hg.integrableOn.mono' hm ?_
    filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hle x hx
  refine ⟨hint, (setIntegral_mono_on hint hg.integrableOn (measurableSet_boxSetND b3 L)
    hle).trans ?_⟩
  have hg0 : ∀ x, 0 ≤ g x := fun x => mul_nonneg (by positivity) (hφ0 _)
  refine (setIntegral_le_integral hg (Eventually.of_forall hg0)).trans ?_
  rw [hgi]; gcongr; linarith

/-- The inputs of `exists_dipole_input` with their weighted energies. The energy with weight the
distance to the face is of order `t⁻²`; the energies that enter as errors are smaller. -/
theorem exists_concentrated_input {L : ℝ} {V : Set R3} (hV : IsOpen V) {p : R3}
    (hpV : p ∈ V) (k : Fin 3) {σ : ℝ} (hσ : |σ| = 1) (hpk : p k = σ * (L / 2))
    (hpo : ∀ a, a ≠ k → |p a| < L / 2) (hL : 0 < L) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ K κ t₀ r₀ : ℝ, 0 < K ∧ 0 < κ ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 < r₀ ∧ ball p r₀ ⊆ V ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∃ (G Φ : R3 → ℝ), ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ Φ ∧ VanishesOffPatch L V G ∧
      (∀ x ∈ boxSetND b3 L, ∑ j : Fin 3, gradVec (fun z => gradVec Φ z j) x j = 0) ∧
      (∀ x ∈ boxSetND b3 L, ‖fderiv ℝ Φ x - fderiv ℝ G x‖ ≤ K) ∧
      (∀ x, r₀ ≤ ‖x - p‖ → fderiv ℝ G x = 0) ∧
      ∫ x in boxSetND b3 L, ‖x - p‖ ^ 2 * ‖fderiv ℝ G x‖ ^ 2 ≤ K / t ∧
      ∫ x in boxSetND b3 L, ‖fderiv ℝ G x‖ ^ 2 ≤ K / t ^ 3 ∧
      ∫ x in boxSetND b3 L, G x ^ 2 ≤ K / t ^ 3 ∧
      ∫ x in boxSetND b3 L, ‖x - p‖ ^ β * ‖x - p‖ * ‖fderiv ℝ G x‖ ^ 2 ≤ K * t ^ β / t ^ 2 ∧
      κ / t ^ 2 ≤ ∫ x in boxSetND b3 L, (L / 2 - σ * x k) * ‖fderiv ℝ G x‖ ^ 2 := by
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  obtain ⟨K, t₀, r₀, hK, ht₀, ht₀1, hr₀, hball, H⟩ :=
    exists_dipole_input hV hpV k hσ hpk hpo hL
  obtain ⟨J, hJ, HJ⟩ := exists_inv_four_bound L
  set w₁ := (volume : Measure R3).real (ball (0 : R3) 1) with hw₁_def
  have hw₁ : 0 < w₁ := by
    rw [hw₁_def, Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨measure_ball_pos _ _ one_pos, measure_ball_lt_top⟩
  refine ⟨K + 4 * K ^ 2 * J, w₁ / 4 ^ 6, t₀, r₀, by positivity, by positivity, ht₀, ht₀1, hr₀,
    hball, fun t ht htt => ?_⟩
  obtain ⟨G, Φ, y, hG, hΦ, hvan, hharm, hS, hpt, hout, hsub, hlow⟩ := H t ht htt
  obtain ⟨hint, hJt⟩ := HJ t y ht fun x hx => (hpt x hx).1
  have hKJ : 0 < K ^ 2 * J := by positivity
  have hmeas := measurableSet_boxSetND b3 L
  have hgc : Continuous fun x => ‖fderiv ℝ G x‖ ^ 2 :=
    (hG.continuous_fderiv (by simp)).norm.pow 2
  have hxc : Continuous fun x : R3 => ‖x - p‖ := (continuous_id.sub continuous_const).norm
  have key : ∀ (f : R3 → ℝ) (c : ℝ), Continuous f → 0 ≤ c →
      (∀ x ∈ boxSetND b3 L, f x ≤ c * (‖x - y‖⁻¹) ^ 4) →
      ∫ x in boxSetND b3 L, f x ≤ c * (J / t) := fun f c hf hc hle => by
    refine (setIntegral_mono_on (integrableOn_box_of_continuous hf) (hint.const_mul c) hmeas
      hle).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hJt hc
  have hr : ∀ x ∈ boxSetND b3 L, 0 < ‖x - y‖ := fun x hx => ht.trans_le (hpt x hx).1
  have hsq : ∀ x ∈ boxSetND b3 L, ‖fderiv ℝ G x‖ ^ 2 ≤ K ^ 2 * (‖x - y‖⁻¹) ^ 6 := fun x hx => by
    have := pow_le_pow_left₀ (norm_nonneg _) (hpt x hx).2.2.1 2
    calc _ ≤ _ := this
      _ = _ := by ring
  have hsqG : ∀ x ∈ boxSetND b3 L, G x ^ 2 ≤ K ^ 2 * (‖x - y‖⁻¹) ^ 6 := fun x hx => by
    have := pow_le_pow_left₀ (abs_nonneg _) (hpt x hx).2.2.2 2
    rw [sq_abs] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have h64 : ∀ x ∈ boxSetND b3 L,
      K ^ 2 * (‖x - y‖⁻¹) ^ 6 ≤ K ^ 2 * (t⁻¹) ^ 2 * (‖x - y‖⁻¹) ^ 4 := fun x hx => by
    have h1 : (‖x - y‖⁻¹) ^ 2 ≤ (t⁻¹) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) (inv_anti₀ ht (hpt x hx).1) 2
    calc _ = K ^ 2 * (‖x - y‖⁻¹) ^ 2 * (‖x - y‖⁻¹) ^ 4 := by ring
      _ ≤ _ := by gcongr
  have hb : K ^ 2 * (t⁻¹) ^ 2 * (J / t) ≤ (K + 4 * K ^ 2 * J) / t ^ 3 := by
    rw [show K ^ 2 * (t⁻¹) ^ 2 * (J / t) = K ^ 2 * J / t ^ 3 by field_simp]
    gcongr; linarith
  refine ⟨G, Φ, hG, hΦ, hvan, hharm, fun x hx => (hS x hx).trans (by linarith), hout,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine (key _ (4 * K ^ 2) ((hxc.pow 2).mul hgc) (by positivity) fun x hx => ?_).trans ?_
    · have hr' := hr x hx
      calc ‖x - p‖ ^ 2 * ‖fderiv ℝ G x‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 * (K ^ 2 * (‖x - y‖⁻¹) ^ 6) := by
            have := (hpt x hx).2.1; have := hsq x hx; gcongr
        _ = _ := by field_simp; ring
    · rw [← mul_div_assoc]; gcongr; linarith
  · exact (key _ _ hgc (by positivity) fun x hx => (hsq x hx).trans (h64 x hx)).trans hb
  · exact (key _ _ (hG.continuous.pow 2) (by positivity)
      fun x hx => (hsqG x hx).trans (h64 x hx)).trans hb
  · have hcβ : Continuous fun x : R3 => ‖x - p‖ ^ β :=
      hxc.rpow_const fun _ => Or.inr hβ.le
    refine (key _ (4 * K ^ 2 * t ^ (β - 1)) ((hcβ.mul hxc).mul hgc) (by positivity)
      fun x hx => ?_).trans ?_
    · have hr' := hr x hx
      have h2 := (hpt x hx).2.1
      have h1 : ‖x - p‖ ^ β ≤ 2 * ‖x - y‖ * t ^ (β - 1) := by
        calc _ ≤ (2 * ‖x - y‖) ^ β := Real.rpow_le_rpow (norm_nonneg _) h2 hβ.le
          _ = 2 * ‖x - y‖ * (2 * ‖x - y‖) ^ (β - 1) := by
              rw [Real.rpow_sub_one (by positivity)]; field_simp
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Real.rpow_le_rpow_of_nonpos ht (by linarith [(hpt x hx).1]) (by linarith)
      calc ‖x - p‖ ^ β * ‖x - p‖ * ‖fderiv ℝ G x‖ ^ 2 ≤
            (2 * ‖x - y‖ * t ^ (β - 1)) * (2 * ‖x - y‖) * (K ^ 2 * (‖x - y‖⁻¹) ^ 6) := by
            have := hsq x hx; gcongr
        _ = _ := by field_simp; ring
    · rw [Real.rpow_sub_one ht.ne', show 4 * K ^ 2 * (t ^ β / t) * (J / t) =
        4 * K ^ 2 * J * t ^ β / t ^ 2 by field_simp]
      gcongr; linarith
  · set B := closedBall (p - (2 * t) • (σ • EuclideanSpace.single k (1 : ℝ))) t with hB_def
    have hd : Continuous fun x : R3 => L / 2 - σ * x k := by fun_prop
    have hdn : ∀ x ∈ boxSetND b3 L, 0 ≤ L / 2 - σ * x k := fun x hx => by
      have h1 := mem_box_coord.1 hx k
      rcases (abs_eq (zero_le_one' ℝ)).1 hσ with h | h <;> rw [h] <;> linarith [h1.1, h1.2]
    have hdB : ∀ x ∈ B, t ≤ L / 2 - σ * x k := fun x hx => by
      rw [hB_def, mem_closedBall, dist_eq_norm] at hx
      have h1 := (PiLp.norm_apply_le (x - (p - (2 * t) • (σ • EuclideanSpace.single k (1 : ℝ))))
        k).trans hx
      have h2 : (x - (p - (2 * t) • (σ • EuclideanSpace.single k (1 : ℝ)))) k =
        x k - σ * (L / 2) + 2 * t * σ := by simp [hpk]; ring
      rw [h2, Real.norm_eq_abs, abs_le] at h1
      rcases (abs_eq (zero_le_one' ℝ)).1 hσ with h | h <;> rw [h] at h1 ⊢ <;>
        linarith [h1.1, h1.2]
    have hf : Continuous fun x : R3 => (L / 2 - σ * x k) * ‖fderiv ℝ G x‖ ^ 2 := hd.mul hgc
    have hfi := integrableOn_box_of_continuous (L := L) hf
    have hvol : (volume : Measure R3).real B = t ^ 3 * w₁ := by
      rw [hB_def, Measure.addHaar_real_closedBall _ _ ht.le]; simp [hw₁_def]
    calc w₁ / 4 ^ 6 / t ^ 2 = ∫ _x in B, t * ((4 * t)⁻¹) ^ 6 := by
          rw [setIntegral_const, hvol, smul_eq_mul]; field_simp
      _ ≤ ∫ x in B, (L / 2 - σ * x k) * ‖fderiv ℝ G x‖ ^ 2 := by
          refine setIntegral_mono_on (integrableOn_const (by
            rw [hB_def]; exact measure_closedBall_lt_top.ne)) (hfi.mono_set hsub)
            measurableSet_closedBall fun x hx => ?_
          obtain ⟨h1, h2⟩ := hlow x hx
          have hr' := hr x (hsub hx)
          have h3 : ((4 * t)⁻¹) ^ 6 ≤ ‖fderiv ℝ G x‖ ^ 2 := by
            calc _ ≤ (‖x - y‖⁻¹) ^ 6 := by gcongr
              _ = ((‖x - y‖⁻¹) ^ 3) ^ 2 := by ring
              _ ≤ _ := by gcongr
          exact mul_le_mul (hdB x hx) h3 (by positivity) (hdn x (hsub hx))
      _ ≤ _ := setIntegral_mono_set hfi ((ae_restrict_iff' hmeas).2
            (Eventually.of_forall fun x hx => mul_nonneg (hdn x hx) (by positivity)))
            (Eventually.of_forall hsub)

/-! ## Conductivities with Hölder continuous gradient -/

/-- The closed box. -/
def closedBox (L : ℝ) : Set R3 := {x | ∀ k, |x k| ≤ L / 2}

theorem convex_closedBox (L : ℝ) : Convex ℝ (closedBox L) := by
  intro x hx z hz a b ha hb hab k
  have h1 := abs_le.1 (hx k)
  have h2 := abs_le.1 (hz k)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 ha, mul_le_mul_of_nonneg_left h1.2 ha,
    mul_le_mul_of_nonneg_left h2.1 hb, mul_le_mul_of_nonneg_left h2.2 hb]

theorem mem_closedBox_of_mem_box {L : ℝ} {x : R3} (hx : x ∈ boxSetND b3 L) : x ∈ closedBox L :=
  fun k => abs_le.2 ⟨(mem_box_coord.1 hx k).1.le, (mem_box_coord.1 hx k).2⟩

/-- `γ` is `C¹` and, on the closed box, `|∇γ| ≤ Λ` and `∇γ` is `β`-Hölder with constant `M`.
Nothing is assumed about the values of `γ` near the boundary. -/
structure HolderGradient (L Λ M β : ℝ) (γ : R3 → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 γ
  grad : ∀ x ∈ closedBox L, ‖fderiv ℝ γ x‖ ≤ Λ
  holder : ∀ x ∈ closedBox L, ∀ z ∈ closedBox L,
    ‖fderiv ℝ γ x - fderiv ℝ γ z‖ ≤ M * ‖x - z‖ ^ β

theorem HolderGradient.sub {L Λ M β : ℝ} {γ₁ γ₂ : R3 → ℝ} (h₁ : HolderGradient L Λ M β γ₁)
    (h₂ : HolderGradient L Λ M β γ₂) :
    HolderGradient L (2 * Λ) (2 * M) β (fun x => γ₁ x - γ₂ x) := by
  have hf : ∀ x, fderiv ℝ (fun x => γ₁ x - γ₂ x) x = fderiv ℝ γ₁ x - fderiv ℝ γ₂ x := fun x =>
    fderiv_fun_sub (h₁.contDiff.differentiable (by norm_num) x)
      (h₂.contDiff.differentiable (by norm_num) x)
  refine ⟨h₁.contDiff.sub h₂.contDiff, fun x hx => ?_, fun x hx z hz => ?_⟩
  · rw [hf]
    exact (norm_sub_le _ _).trans (by linarith [h₁.grad x hx, h₂.grad x hx])
  · rw [hf, hf, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith [h₁.holder x hx z hz, h₂.holder x hx z hz])

theorem HolderGradient.abs_sub_le {L Λ M β : ℝ} {γ : R3 → ℝ} (h : HolderGradient L Λ M β γ)
    {x z : R3} (hx : x ∈ closedBox L) (hz : z ∈ closedBox L) : |γ x - γ z| ≤ Λ * ‖x - z‖ :=
  (convex_closedBox L).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h.contDiff.differentiable (by norm_num) x) h.grad hz hx

/-- First order expansion with the derivative at `p`, for two points of the box that are at
distance at most `r` from `p`. -/
theorem HolderGradient.taylor {L Λ M β : ℝ} {γ : R3 → ℝ} (h : HolderGradient L Λ M β γ)
    (hM : 0 ≤ M) (hβ : 0 ≤ β) {p x z : R3} {r : ℝ} (hp : p ∈ closedBox L) (hx : x ∈ closedBox L)
    (hz : z ∈ closedBox L) (hxr : ‖x - p‖ ≤ r) (hzr : ‖z - p‖ ≤ r) :
    |γ x - γ z - fderiv ℝ γ p (x - z)| ≤ M * r ^ β * ‖x - z‖ := by
  have hs : Convex ℝ (closedBox L ∩ closedBall p r) :=
    (convex_closedBox L).inter (convex_closedBall p r)
  refine hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f' := fun x => fderiv ℝ γ x)
    (fun w _ => (h.contDiff.differentiable (by norm_num) w).hasFDerivAt.hasFDerivWithinAt)
    (fun w (hw : w ∈ closedBox L ∩ closedBall p r) => (h.holder w hw.1 p hp).trans ?_)
    ⟨hz, by rwa [mem_closedBall, dist_eq_norm]⟩
    ⟨hx, by rwa [mem_closedBall, dist_eq_norm]⟩
  have h1 : ‖w - p‖ ≤ r := by rw [← dist_eq_norm]; exact hw.2
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h1 hβ) hM

/-! ## The pairing on a dipole input -/

/-- `⟨Λ_γ G, G⟩` is the energy `∫ γ |∇G|²` up to an error controlled by the energy with weight
`‖x - p‖²`. -/
theorem pairing_energy_le {L c C Λ M β K : ℝ} (hL : 0 < L) (hc : 0 < c)
    {γ : R3 → ℝ} (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C)
    (hH : HolderGradient L Λ M β γ) {p : R3} (hp : p ∈ closedBox L) {G Φ : R3 → ℝ}
    (hG : ContDiff ℝ ∞ G) (hΦ : ContDiff ℝ ∞ Φ)
    (hharm : ∀ x ∈ boxSetND b3 L, ∑ j : Fin 3, gradVec (fun z => gradVec Φ z j) x j = 0)
    (hS : ∀ x ∈ boxSetND b3 L, ‖fderiv ℝ Φ x - fderiv ℝ G x‖ ≤ K) :
    |weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
        (embH1 L hL G (contDiff_one_of_top hG)) (embH1 L hL G (contDiff_one_of_top hG)) -
      ∫ x in boxSetND b3 L, γ x * ‖fderiv ℝ G x‖ ^ 2| ≤
      1 / c * (2 * Λ ^ 2 * (∫ x in boxSetND b3 L, ‖x - p‖ ^ 2 * ‖fderiv ℝ G x‖ ^ 2) +
        2 * C ^ 2 * K ^ 2 * (volume : Measure R3).real (boxSetND b3 L)) := by
  have hC : 0 < C := by linarith [(hb 0).1, (hb 0).2]
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hH.grad p hp)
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
  have hBG : h1AnisoBilin L (isoMat3 γ) Gh Gh =
      ∫ x in boxSetND b3 L, γ x * ‖fderiv ℝ G x‖ ^ 2 := by
    rw [hGh, h1AnisoBilin_embH1]
    unfold anisoWeakBilin anisoWeakEnergy
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [dotProduct_isoMat3, ← sum_gradVec_sq]
    simp only [sq]
  have hΦc : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv (by simp)
  have hGc : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  have hosc : ∫ x in boxSetND b3 L, ‖γ x • fderiv ℝ G x - γ p • fderiv ℝ Φ x‖ ^ 2 ≤
      2 * Λ ^ 2 * (∫ x in boxSetND b3 L, ‖x - p‖ ^ 2 * ‖fderiv ℝ G x‖ ^ 2) +
        2 * C ^ 2 * K ^ 2 * (volume : Measure R3).real (boxSetND b3 L) := by
    refine integral_box_le_affine (((hγ.smul hGc).sub (hΦc.const_smul (γ p))).norm.pow 2)
      (((continuous_id.sub continuous_const).norm.pow 2).mul (hGc.norm.pow 2)) fun x hx => ?_
    have h1 : γ x • fderiv ℝ G x - γ p • fderiv ℝ Φ x =
        (γ x - γ p) • fderiv ℝ G x - γ p • (fderiv ℝ Φ x - fderiv ℝ G x) := by module
    have h2 : ‖γ x • fderiv ℝ G x - γ p • fderiv ℝ Φ x‖ ≤
        Λ * ‖x - p‖ * ‖fderiv ℝ G x‖ + C * K := by
      rw [h1]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (hc.trans_le (hb p).1)]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (hH.abs_sub_le (mem_closedBox_of_mem_box hx) hp) (norm_nonneg _))
        (mul_le_mul (hb p).2 (hS x hx) (norm_nonneg _) hC.le)
    have h3 : (Λ * ‖x - p‖ * ‖fderiv ℝ G x‖ + C * K) ^ 2 ≤
        2 * Λ ^ 2 * (‖x - p‖ ^ 2 * ‖fderiv ℝ G x‖ ^ 2) + 2 * C ^ 2 * K ^ 2 := by
      nlinarith [sq_nonneg (Λ * ‖x - p‖ * ‖fderiv ℝ G x‖ - C * K)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans h3
  have hP : weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) Gh Gh -
      ∫ x in boxSetND b3 L, γ x * ‖fderiv ℝ G x‖ ^ 2 = -h1AnisoBilin L (isoMat3 γ) e e := by
    rw [← hBG]; linarith [hgap]
  rw [hP, abs_neg, abs_of_nonneg hee0]
  exact hcor.trans (mul_le_mul_of_nonneg_left hosc (by positivity))

/-! ## The normal derivative -/

theorem norm_le_of_coord {u v : R3} (h : ∀ a, |u a| ≤ |v a|) : ‖u‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (h a) 2

/-- Near `p` on a face, `f` is `-σ D` times the distance to the face, up to `ε` and a term of
order `1 + β`, if `|f| ≤ ε` on the face. -/
theorem face_expansion {L Λ M β ε σ r₀ : ℝ} (hM : 0 ≤ M) (hβ : 0 < β) {f G : R3 → ℝ} {V : Set R3}
    {p : R3} (hpQ : p ∈ closedBox L) {k : Fin 3} (hpσ : p k = σ * (L / 2)) (hσ2 : σ * σ = 1)
    (hball : ball p r₀ ⊆ V) (hout : ∀ x, r₀ ≤ ‖x - p‖ → fderiv ℝ G x = 0)
    (hf : HolderGradient L Λ (2 * M) β f)
    (hval : ∀ z ∈ V, z ∈ closedBox L → z k = p k → |f z| ≤ ε) (x : R3)
    (hx : x ∈ boxSetND b3 L) :
    |f x * ‖fderiv ℝ G x‖ ^ 2 + σ * fderiv ℝ f p (EuclideanSpace.single k 1) *
        ((L / 2 - σ * x k) * ‖fderiv ℝ G x‖ ^ 2)| ≤
      ε * ‖fderiv ℝ G x‖ ^ 2 + 2 * M * (‖x - p‖ ^ β * ‖x - p‖ * ‖fderiv ℝ G x‖ ^ 2) := by
  set D := fderiv ℝ f p (EuclideanSpace.single k 1) with hD_def
  set g : R3 → ℝ := fun x => ‖fderiv ℝ G x‖ ^ 2 with hg_def
  have hg0 : ∀ x, 0 ≤ g x := fun x => by positivity
  change |f x * g x + σ * D * ((L / 2 - σ * x k) * g x)| ≤
    ε * g x + 2 * M * (‖x - p‖ ^ β * ‖x - p‖ * g x)
  rcases lt_or_ge ‖x - p‖ r₀ with h | h
  swap
  · have : g x = 0 := by simp [hg_def, hout x h]
    simp [this]
  have hxQ := mem_closedBox_of_mem_box hx
  set d := L / 2 - σ * x k with hd_def
  set z : R3 := x + (d * σ) • EuclideanSpace.single k (1 : ℝ) with hz_def
  have hzk : z k = p k := by
    have : z k = x k + d * σ := by simp [hz_def]
    rw [this, hpσ, hd_def]; linear_combination (-(x k)) * hσ2
  have hza : ∀ a, a ≠ k → z a = x a := fun a ha => by simp [hz_def, ha]
  have hzp : ‖z - p‖ ≤ ‖x - p‖ := norm_le_of_coord fun a => by
    by_cases ha : a = k
    · subst ha; simp [hzk]
    · simp [hza a ha]
  have hzQ : z ∈ closedBox L := fun a => by
    by_cases ha : a = k
    · rw [ha, hzk]; exact hpQ k
    · rw [hza a ha]; exact hxQ a
  have hzV : z ∈ V := hball (by rw [mem_ball, dist_eq_norm]; exact hzp.trans_lt h)
  have hfz : |f z| ≤ ε := hval z hzV hzQ hzk
  have hxz : x - z = (-(d * σ)) • EuclideanSpace.single k (1 : ℝ) := by
    rw [hz_def]; module
  have hd : ‖x - z‖ ≤ ‖x - p‖ := norm_le_of_coord fun a => by
    by_cases ha : a = k
    · subst ha; simp [hzk]
    · simp [hza a ha]
  have htay := hf.taylor (by linarith) hβ.le hpQ hxQ hzQ le_rfl hzp
  have hD' : fderiv ℝ f p (x - z) = -(d * σ) * D := by rw [hxz, map_smul, smul_eq_mul]
  rw [hD'] at htay
  have h2 : |f x + σ * D * d| ≤ ε + 2 * M * (‖x - p‖ ^ β * ‖x - p‖) := by
    have e : f x + σ * D * d = f z + (f x - f z - -(d * σ) * D) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add hfz (htay.trans ?_))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity)) (by linarith)
  rw [show f x * g x + σ * D * (d * g x) = (f x + σ * D * d) * g x by ring, abs_mul,
    abs_of_nonneg (hg0 x)]
  calc _ ≤ _ := mul_le_mul_of_nonneg_right h2 (hg0 x)
    _ = _ := by ring

/-- The choice `t = t₀ ε^{1/(1+β)}` balances the errors. -/
theorem final_arith {c C Λ M β K κ t₀ W ε D E : ℝ} (hc : 0 < c) (hK : 0 < K) (hκ : 0 < κ)
    (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1) (hM : 0 ≤ M) (hβ : 0 < β) (hβ1 : β ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hW : 0 ≤ W) (hD : 0 ≤ D) (e₅ : κ / (t₀ * ε ^ (1 / (1 + β))) ^ 2 ≤ E)
    (hDE : D * E ≤ ε * (3 * (K / (t₀ * ε ^ (1 / (1 + β))) ^ 3)) +
      2 * M * (K * (t₀ * ε ^ (1 / (1 + β))) ^ β / (t₀ * ε ^ (1 / (1 + β))) ^ 2) +
      2 * (1 / c * (2 * Λ ^ 2 * (K / (t₀ * ε ^ (1 / (1 + β)))) + 2 * C ^ 2 * K ^ 2 * W))) :
    D ≤ (3 * K / t₀ + 2 * M * K + 2 / c * (2 * Λ ^ 2 * K + 2 * C ^ 2 * K ^ 2 * W)) / κ *
      ε ^ (β / (1 + β)) := by
  have h1β : 0 < 1 + β := by linarith
  set θ := β / (1 + β) with hθ_def
  set τ := ε ^ (1 / (1 + β)) with hτ_def
  have hτ : 0 < τ := Real.rpow_pos_of_pos hε _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one hε.le hε1 (by positivity)
  have hτβ : τ ^ β = ε ^ θ := by
    rw [hτ_def, ← Real.rpow_mul hε.le, hθ_def]; congr 1; field_simp
  have hετ : ε / τ = ε ^ θ := by
    rw [hτ_def, div_eq_iff hτ.ne', ← Real.rpow_add hε, hθ_def, ← add_div, add_comm β,
      div_self h1β.ne', Real.rpow_one]
  set t := t₀ * τ with ht_def
  have ht : 0 < t := by positivity
  have htt : t ≤ t₀ := mul_le_of_le_one_right ht₀.le hτ1
  have ht1 : t ≤ 1 := htt.trans ht₀1
  have hDκ : D * κ ≤ 3 * K * (ε / t) + 2 * M * K * t ^ β +
      2 / c * (2 * Λ ^ 2 * K * t + 2 * C ^ 2 * K ^ 2 * W * t ^ 2) := by
    have h5 := (mul_le_mul_of_nonneg_left e₅ hD).trans hDE
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg t)
    calc D * κ = t ^ 2 * (D * (κ / t ^ 2)) := by field_simp
      _ ≤ _ := h6
      _ = _ := by field_simp
  have hεt : ε / t = ε ^ θ / t₀ := by rw [← hετ, ht_def]; field_simp
  have hεθ : 0 < ε ^ θ := Real.rpow_pos_of_pos hε _
  have htβ : t ^ β ≤ ε ^ θ := by
    rw [← hτβ]
    exact Real.rpow_le_rpow ht.le (mul_le_of_le_one_left hτ.le ht₀1) hβ.le
  have htε : t ≤ ε ^ θ := by
    refine le_trans ?_ htβ
    calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ht ht1 hβ1
  have ht2 : t ^ 2 ≤ ε ^ θ := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
  refine hDκ.trans ?_
  rw [hεt]
  calc _ ≤ 3 * K * (ε ^ θ / t₀) + 2 * M * K * ε ^ θ +
      2 / c * (2 * Λ ^ 2 * K * ε ^ θ + 2 * C ^ 2 * K ^ 2 * W * ε ^ θ) := by gcongr
    _ = _ := by ring

/-- **The normal derivative at a point of an open face.** The bound is uniform over all pairs of
conductivities with the given constants. -/
theorem normal_deriv_sub_le {L c C Λ M β : ℝ} (hL : 0 < L) (hc : 0 < c) (hcC : c ≤ C)
    (hM : 0 ≤ M) (hβ : 0 < β) (hβ1 : β ≤ 1) {V : Set R3} (hV : IsOpen V) {p : R3}
    (hpV : p ∈ V) (k : Fin 3) (hpk : |p k| = L / 2) (hpo : ∀ a, a ≠ k → |p a| < L / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (γ₁ γ₂ : R3 → ℝ) (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
      (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) (ε : ℝ),
      HolderGradient L Λ M β γ₁ → HolderGradient L Λ M β γ₂ → 0 < ε → ε ≤ 1 →
      LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V V ε →
      |fderiv ℝ γ₁ p (EuclideanSpace.single k 1) - fderiv ℝ γ₂ p (EuclideanSpace.single k 1)| ≤
        K * ε ^ (β / (1 + β)) := by
  obtain ⟨σ, hσ, hpσ⟩ : ∃ σ : ℝ, |σ| = 1 ∧ p k = σ * (L / 2) := by
    rcases (abs_eq (by linarith)).1 hpk with h | h
    · exact ⟨1, by simp, by rw [h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [h]; ring⟩
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hC : 0 < C := hc.trans_le hcC
  have hpQ : p ∈ closedBox L := fun a => by
    by_cases ha : a = k
    · rw [ha, hpk]
    · exact (hpo a ha).le
  obtain ⟨K, κ, t₀, r₀, hK, hκ, ht₀, ht₀1, hr₀, hball, H⟩ :=
    exists_concentrated_input hV hpV k hσ hpσ hpo hL hβ hβ1
  set W := (volume : Measure R3).real (boxSetND b3 L) with hW_def
  have hW : 0 ≤ W := measureReal_nonneg
  set T := 3 * K / t₀ + 2 * M * K + 2 / c * (2 * Λ ^ 2 * K + 2 * C ^ 2 * K ^ 2 * W) with hT_def
  have hT : 0 < T := by positivity
  refine ⟨T / κ, by positivity, fun γ₁ γ₂ hγ₁ hγ₂ hb₁ hb₂ ε h₁ h₂ hε hε1 hdata => ?_⟩
  have hτ1 : ε ^ (1 / (1 + β)) ≤ 1 := Real.rpow_le_one hε.le hε1 (by positivity)
  set t := t₀ * ε ^ (1 / (1 + β)) with ht_def
  have ht : 0 < t := mul_pos ht₀ (Real.rpow_pos_of_pos hε _)
  have htt : t ≤ t₀ := mul_le_of_le_one_right ht₀.le hτ1
  obtain ⟨G, Φ, hG, hΦ, hvan, hharm, hS, hout, e₁, e₂, e₃, e₄, e₅⟩ := H t ht htt
  set f : R3 → ℝ := fun x => γ₁ x - γ₂ x with hf_def
  have hf : HolderGradient L (2 * Λ) (2 * M) β f := h₁.sub h₂
  have hfc : Continuous f := hγ₁.sub hγ₂
  set D := fderiv ℝ f p (EuclideanSpace.single k 1) with hD_def
  have hDeq : fderiv ℝ γ₁ p (EuclideanSpace.single k 1) -
      fderiv ℝ γ₂ p (EuclideanSpace.single k 1) = D := by
    rw [hD_def, hf_def, fderiv_fun_sub (h₁.contDiff.differentiable (by norm_num) p)
      (h₂.contDiff.differentiable (by norm_num) p), sub_apply]
  rw [hDeq]
  set g : R3 → ℝ := fun x => ‖fderiv ℝ G x‖ ^ 2 with hg_def
  have hgc : Continuous g := (hG.continuous_fderiv (by simp)).norm.pow 2
  have hg0 : ∀ x, 0 ≤ g x := fun x => by positivity
  -- the expansion of `f` at the face
  have hpt : ∀ x ∈ boxSetND b3 L, |f x * g x + σ * D * ((L / 2 - σ * x k) * g x)| ≤
      ε * g x + 2 * M * (‖x - p‖ ^ β * ‖x - p‖ * g x) :=
    face_expansion hM hβ hpQ hpσ hσ2 hball hout hf fun z hzV hzQ hzk =>
      boundary_value_abs_sub_le hL hc hγ₁ hγ₂ hb₁ hb₂ hV hV hε.le hdata
        hzV hzV ⟨hzQ, k, by rw [hzk, hpk]⟩
  -- integrate
  have hcβ : Continuous fun x : R3 => ‖x - p‖ ^ β * ‖x - p‖ * g x :=
    (((continuous_id.sub continuous_const).norm.rpow_const fun _ => Or.inr hβ.le).mul
      (continuous_id.sub continuous_const).norm).mul hgc
  have hcd : Continuous fun x : R3 => (L / 2 - σ * x k) * g x := by fun_prop
  have i₁ : IntegrableOn (fun x => γ₁ x * g x) (boxSetND b3 L) :=
    integrableOn_box_of_continuous (hγ₁.mul hgc)
  have i₂ : IntegrableOn (fun x => γ₂ x * g x) (boxSetND b3 L) :=
    integrableOn_box_of_continuous (hγ₂.mul hgc)
  have i₃ : IntegrableOn (fun x => f x * g x) (boxSetND b3 L) :=
    integrableOn_box_of_continuous (hfc.mul hgc)
  have i₄ := integrableOn_box_of_continuous (L := L) hcd
  have i₅ := integrableOn_box_of_continuous (L := L) hgc
  have i₆ := integrableOn_box_of_continuous (L := L) hcβ
  set I := ∫ x in boxSetND b3 L, f x * g x with hI_def
  set E := ∫ x in boxSetND b3 L, (L / 2 - σ * x k) * g x with hE_def
  set N := ∫ x in boxSetND b3 L, g x with hN_def
  have hN0 : 0 ≤ N := integral_nonneg hg0
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) e₅
  have hI12 : I = (∫ x in boxSetND b3 L, γ₁ x * g x) - ∫ x in boxSetND b3 L, γ₂ x * g x := by
    rw [hI_def, ← integral_sub i₁ i₂]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hf_def]; ring)
  have hmain : |I + σ * D * E| ≤ ε * N + 2 * M * (K * t ^ β / t ^ 2) := by
    rw [hI_def, hE_def, ← integral_const_mul, ← integral_add i₃ (i₄.const_mul _)]
    refine (abs_integral_le_integral_abs).trans ((setIntegral_mono_on
      (i₃.add (i₄.const_mul _)).abs ((i₅.const_mul ε).add (i₆.const_mul (2 * M)))
      (measurableSet_boxSetND b3 L) hpt).trans ?_)
    simp only [Pi.add_apply]
    rw [integral_add (i₅.const_mul ε) (i₆.const_mul (2 * M)), integral_const_mul,
      integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e₄ (by linarith))
  -- the data
  have p₁ := pairing_energy_le hL hc hγ₁ hb₁ h₁ hpQ hG hΦ hharm hS
  have p₂ := pairing_energy_le hL hc hγ₂ hb₂ h₂ hpQ hG hΦ hharm hS
  have h3 := hdata G G hG hG hvan hvan
  set Gh := embH1 L hL G (contDiff_one_of_top hG) with hGh
  have hnorm : boxNorm L Gh * boxNorm L Gh ≤ K / t ^ 3 + N := by
    have h0 : 0 ≤ h1ValNormSq L Gh + h1GradNormSq L Gh := add_nonneg (sq_nonneg _) (sq_nonneg _)
    unfold boxNorm
    rw [Real.mul_self_sqrt h0, hGh, h1ValNormSq_embH1, h1GradNormSq_embH1]
    exact add_le_add e₃
      (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => sum_gradVec_sq G x)))
  rw [mul_assoc] at h3
  have h3' := h3.trans (mul_le_mul_of_nonneg_left hnorm hε.le)
  set P := 1 / c * (2 * Λ ^ 2 * (∫ x in boxSetND b3 L, ‖x - p‖ ^ 2 * ‖fderiv ℝ G x‖ ^ 2) +
        2 * C ^ 2 * K ^ 2 * W) with hP_def
  have hPle : P ≤ 1 / c * (2 * Λ ^ 2 * (K / t) + 2 * C ^ 2 * K ^ 2 * W) := by
    rw [hP_def]; gcongr
  have hIle : |I| ≤ ε * (K / t ^ 3 + N) + 2 * P := by
    rw [hI12]
    rw [abs_le] at p₁ p₂ h3' ⊢
    constructor <;> linarith [p₁.1, p₁.2, p₂.1, p₂.2, h3'.1, h3'.2]
  have hDE : |D| * E ≤ ε * (3 * (K / t ^ 3)) + 2 * M * (K * t ^ β / t ^ 2) +
      2 * (1 / c * (2 * Λ ^ 2 * (K / t) + 2 * C ^ 2 * K ^ 2 * W)) := by
    have h4 : |σ * D * E| ≤ |I + σ * D * E| + |I| := by
      have := abs_sub (I + σ * D * E) I
      rwa [add_sub_cancel_left] at this
    rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hE0] at h4
    have := mul_le_mul_of_nonneg_left e₂ hε.le
    linarith
  exact final_arith hc hK hκ ht₀ ht₀1 hM hβ hβ1 hε hε1 hW (abs_nonneg D) e₅ hDE

/-! ## The whole gradient -/

/-- **Tangential derivatives.** If `|f| ≤ ε` on the part of the face `x k = p k` in `V`, then the
derivatives of `f` at `p` along the face are `O(ε^{β/(1+β)})`. -/
theorem tangential_deriv_le {L Λ M β r₀ : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (hβ : 0 < β)
    (hr₀ : 0 < r₀) {V : Set R3} {p : R3} (hpQ : p ∈ closedBox L) (hball : ball p r₀ ⊆ V)
    {j k : Fin 3} (hjk : j ≠ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : R3 → ℝ) (ε : ℝ), HolderGradient L Λ (2 * M) β f → 0 < ε → ε ≤ 1 →
      (∀ z ∈ V, z ∈ closedBox L → z k = p k → |f z| ≤ ε) →
      |fderiv ℝ f p (EuclideanSpace.single j 1)| ≤ K * ε ^ (β / (1 + β)) := by
  obtain ⟨s₀, hs₀, hs₀1, hs₀L, hs₀r⟩ : ∃ s₀ > 0, s₀ ≤ 1 ∧ s₀ ≤ L / 2 ∧ s₀ < r₀ :=
    ⟨min (min 1 (L / 2)) (r₀ / 2), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans_lt (by linarith)⟩
  refine ⟨2 / s₀ + 2 * M, by positivity, fun f ε hf hε hε1 hval => ?_⟩
  have h1β : 0 < 1 + β := by linarith
  set θ := β / (1 + β) with hθ_def
  set τ := ε ^ (1 / (1 + β)) with hτ_def
  have hτ : 0 < τ := Real.rpow_pos_of_pos hε _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one hε.le hε1 (by positivity)
  have hτβ : τ ^ β = ε ^ θ := by
    rw [hτ_def, ← Real.rpow_mul hε.le, hθ_def]; congr 1; field_simp
  have hετ : ε / τ = ε ^ θ := by
    rw [hτ_def, div_eq_iff hτ.ne', ← Real.rpow_add hε, hθ_def, ← add_div, add_comm β,
      div_self h1β.ne', Real.rpow_one]
  set s := s₀ * τ with hs_def
  have hs : 0 < s := by positivity
  have hss : s ≤ s₀ := mul_le_of_le_one_right hs₀.le hτ1
  -- a step along the face that stays in the box
  obtain ⟨ν, hν, hνp⟩ : ∃ ν : ℝ, |ν| = 1 ∧ |p j + s * ν| ≤ L / 2 := by
    have h := abs_le.1 (hpQ j)
    rcases le_total 0 (p j) with h0 | h0
    · exact ⟨-1, by simp, abs_le.2 ⟨by linarith, by linarith [h.2]⟩⟩
    · exact ⟨1, by simp, abs_le.2 ⟨by linarith [h.1], by linarith⟩⟩
  set z : R3 := p + (s * ν) • EuclideanSpace.single j (1 : ℝ) with hz_def
  have hzj : z j = p j + s * ν := by simp [hz_def]
  have hza : ∀ a, a ≠ j → z a = p a := fun a ha => by simp [hz_def, ha]
  have hzp' : z - p = (s * ν) • EuclideanSpace.single j (1 : ℝ) := by rw [hz_def]; module
  have hzp : ‖z - p‖ = s := by
    rw [hzp', norm_smul, Real.norm_eq_abs, abs_mul, hν, abs_of_pos hs]; simp
  have hzQ : z ∈ closedBox L := fun a => by
    by_cases ha : a = j
    · rw [ha, hzj]; exact hνp
    · rw [hza a ha]; exact hpQ a
  have hzV : z ∈ V := hball (by rw [mem_ball, dist_eq_norm, hzp]; linarith)
  have f1 := hval z hzV hzQ (hza k hjk.symm)
  have f2 := hval p (hball (mem_ball_self hr₀)) hpQ rfl
  have htay := hf.taylor (by linarith) hβ.le hpQ hzQ hpQ hzp.le (by simpa using hs.le)
  set D := fderiv ℝ f p (EuclideanSpace.single j 1) with hD_def
  have hD' : fderiv ℝ f p (z - p) = s * ν * D := by rw [hzp', map_smul, smul_eq_mul]
  rw [hD', hzp] at htay
  have h1 : |s * ν * D| ≤ 2 * ε + 2 * M * s ^ β * s := by
    rw [abs_le] at f1 f2 htay ⊢
    constructor <;> linarith [f1.1, f1.2, f2.1, f2.2, htay.1, htay.2]
  rw [abs_mul, abs_mul, hν, mul_one, abs_of_pos hs] at h1
  have h2 : |D| ≤ 2 * (ε / s) + 2 * M * s ^ β := by
    refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) hs
    field_simp
  have h3 : ε / s = ε ^ θ / s₀ := by rw [← hετ, hs_def]; field_simp
  have h4 : s ^ β ≤ ε ^ θ := by
    rw [← hτβ]; exact Real.rpow_le_rpow hs.le (mul_le_of_le_one_left hτ.le hs₀1) hβ.le
  calc |D| ≤ _ := h2
    _ ≤ 2 * (ε ^ θ / s₀) + 2 * M * ε ^ θ := by rw [h3]; gcongr
    _ = _ := by ring

theorem norm_le_sum_coord (l : R3 →L[ℝ] ℝ) :
    ‖l‖ ≤ ∑ j : Fin 3, |l (EuclideanSpace.single j 1)| := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [← sum_sq_eq_norm_sq]
  calc ∑ j : Fin 3, l (b3 j) ^ 2 = ∑ j : Fin 3, |l (EuclideanSpace.single j 1)| ^ 2 :=
        Finset.sum_congr rfl fun j _ => by simp [b3, EuclideanSpace.basisFun_apply]
    _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

/-- **The overlap of the patches determines the gradient, with a Hölder rate and no known layer.**
Let `p` be any point of the boundary of the box in `V_D ∩ V_N`, edges and corners included. For
conductivities with values in `[c, C]` whose gradient is bounded by `Λ` and `β`-Hölder with
constant `M` on the closed box, `ε`-close local data give
`‖∇γ₁ p - ∇γ₂ p‖ ≤ K ε^{β/(1+β)}`, with `K` the same for all such pairs. -/
theorem boundary_gradient_sub_le {L c C Λ M β : ℝ} (hL : 0 < L) (hc : 0 < c) (hcC : c ≤ C)
    (hM : 0 ≤ M) (hβ : 0 < β) (hβ1 : β ≤ 1) {V_D V_N : Set R3} (hVD : IsOpen V_D)
    (hVN : IsOpen V_N) {p : R3} (hpD : p ∈ V_D) (hpN : p ∈ V_N) (hp : IsBoxBdryPoint L p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (γ₁ γ₂ : R3 → ℝ) (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
      (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) (ε : ℝ),
      HolderGradient L Λ M β γ₁ → HolderGradient L Λ M β γ₂ → 0 < ε → ε ≤ 1 →
      LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N ε →
      ‖fderiv ℝ γ₁ p - fderiv ℝ γ₂ p‖ ≤ K * ε ^ (β / (1 + β)) := by
  obtain ⟨hpQ, k, hk⟩ := hp
  have hV : IsOpen (V_D ∩ V_N) := hVD.inter hVN
  have hpV : p ∈ V_D ∩ V_N := ⟨hpD, hpN⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hV p hpV
  have key : ∀ j : Fin 3, ∃ K : ℝ, 0 < K ∧ ∀ (γ₁ γ₂ : R3 → ℝ) (hγ₁ : Continuous γ₁)
      (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
      (ε : ℝ), HolderGradient L Λ M β γ₁ → HolderGradient L Λ M β γ₂ → 0 < ε → ε ≤ 1 →
      LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N ε →
      |(fderiv ℝ γ₁ p - fderiv ℝ γ₂ p) (EuclideanSpace.single j 1)| ≤
        K * ε ^ (β / (1 + β)) := fun j => by
    by_cases hj : ∃ i, i ≠ j ∧ |p i| = L / 2
    · obtain ⟨i, hij, hi⟩ := hj
      obtain ⟨K, hK, H⟩ := tangential_deriv_le (Λ := 2 * Λ) hL hM hβ hr₀ hpQ hball hij.symm
      refine ⟨K, hK, fun γ₁ γ₂ hγ₁ hγ₂ hb₁ hb₂ ε h₁ h₂ hε hε1 hdata => ?_⟩
      have h := H _ ε (h₁.sub h₂) hε hε1 fun z hzV hzQ hzi =>
        boundary_value_abs_sub_le hL hc hγ₁ hγ₂ hb₁ hb₂ hVD hVN hε.le hdata hzV.1 hzV.2
          ⟨hzQ, i, by rw [hzi, hi]⟩
      rwa [fderiv_fun_sub (h₁.contDiff.differentiable (by norm_num) p)
        (h₂.contDiff.differentiable (by norm_num) p)] at h
    · push Not at hj
      have hjk : j = k := by
        by_contra h; exact hj k (Ne.symm h) hk
      subst hjk
      obtain ⟨K, hK, H⟩ := normal_deriv_sub_le (Λ := Λ) hL hc hcC hM hβ hβ1 hV hpV j hk
        fun a ha => lt_of_le_of_ne (hpQ a) (hj a ha)
      refine ⟨K, hK, fun γ₁ γ₂ hγ₁ hγ₂ hb₁ hb₂ ε h₁ h₂ hε hε1 hdata => ?_⟩
      rw [sub_apply]
      exact H γ₁ γ₂ hγ₁ hγ₂ hb₁ hb₂ ε h₁ h₂ hε hε1
        (localDtNClose_mono hdata inter_subset_left inter_subset_right)
  choose K hK H using key
  refine ⟨∑ j, K j, Finset.sum_pos (fun j _ => hK j) Finset.univ_nonempty,
    fun γ₁ γ₂ hγ₁ hγ₂ hb₁ hb₂ ε h₁ h₂ hε hε1 hdata => ?_⟩
  refine (norm_le_sum_coord _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => H j γ₁ γ₂ hγ₁ hγ₂ hb₁ hb₂ ε h₁ h₂ hε hε1 hdata

/-- Exact data on the patches determine the value and the gradient at every boundary point in the
overlap. -/
theorem boundary_jet_eq {L c C Λ M β : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hM : 0 ≤ M) (hβ : 0 < β) (hβ1 : β ≤ 1) {V_D V_N : Set R3} (hVD : IsOpen V_D)
    (hVN : IsOpen V_N) {p : R3} (hpD : p ∈ V_D) (hpN : p ∈ V_N) (hp : IsBoxBdryPoint L p)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
    (h₁ : HolderGradient L Λ M β γ₁) (h₂ : HolderGradient L Λ M β γ₂)
    (hdata : LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N 0) :
    γ₁ p = γ₂ p ∧ fderiv ℝ γ₁ p = fderiv ℝ γ₂ p := by
  have hcC : c ≤ C := (hb₁ 0).1.trans (hb₁ 0).2
  refine ⟨sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (boundary_value_abs_sub_le hL hc hγ₁ hγ₂
    hb₁ hb₂ hVD hVN le_rfl hdata hpD hpN hp) (abs_nonneg _))), ?_⟩
  obtain ⟨K, hK, H⟩ := boundary_gradient_sub_le (Λ := Λ) hL hc hcC hM hβ hβ1 hVD hVN hpD hpN hp
  have hθ : 0 < β / (1 + β) := by positivity
  have hlim : Tendsto (fun ε : ℝ => K * ε ^ (β / (1 + β))) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 _ (Or.inr hθ.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).const_mul K
    rwa [Real.zero_rpow hθ.ne', mul_zero] at h
  have h0 : ‖fderiv ℝ γ₁ p - fderiv ℝ γ₂ p‖ ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    refine H γ₁ γ₂ hγ₁ hγ₂ hb₁ hb₂ ε h₁ h₂ hε.1 hε.2.le fun g h hg hh hgV hhV => ?_
    refine (hdata g h hg hh hgV hhV).trans ?_
    rw [zero_mul, zero_mul]
    exact mul_nonneg (mul_nonneg hε.1.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-! ## A layer in which `√γ` is affine -/

/-- If `√γ` is affine on an open set containing `p`, it is given there by the value and the
gradient of `γ` at `p`. -/
theorem sqrt_eq_of_affine {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hpos : ∀ x, 0 < γ x) {S : Set R3}
    (hS : IsOpen S) {p : R3} (hp : p ∈ S) {a : ℝ} {l : R3 →L[ℝ] ℝ}
    (h : ∀ x ∈ S, √(γ x) = a + l x) {x : R3} (hx : x ∈ S) :
    √(γ x) = √(γ p) + (1 / (2 * √(γ p))) * fderiv ℝ γ p (x - p) := by
  have h1 : HasFDerivAt (fun x => √(γ x)) ((1 / (2 * √(γ p))) • fderiv ℝ γ p) p :=
    (hγ.differentiable (by norm_num) p).hasFDerivAt.sqrt (hpos p).ne'
  have h2 : HasFDerivAt (fun x => √(γ x)) l p := by
    refine (l.hasFDerivAt.const_add a).congr_of_eventuallyEq ?_
    filter_upwards [hS.mem_nhds hp] with z hz using h z hz
  have h3 := h1.unique h2
  have h4 : (1 / (2 * √(γ p))) * fderiv ℝ γ p (x - p) = l (x - p) := by
    rw [← h3]; simp
  rw [h4, h x hx, h p hp, map_sub]; ring

/-- **A layer of unknown affine `√γ`.** If `√γ₁` and `√γ₂` are affine, with unknown and possibly
different coefficients, on an open set `S` containing one boundary point `p` in the overlap of the
patches, then `|γ₁ - γ₂| ≤ K ε^{β/(1+β)}` on the whole of `S` in the closed box. Constant layers
are the case of zero slope. -/
theorem affine_layer_sub_le {L c C Λ M β : ℝ} (hL : 0 < L) (hc : 0 < c) (hcC : c ≤ C)
    (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 < β) (hβ1 : β ≤ 1) {V_D V_N : Set R3} (hVD : IsOpen V_D)
    (hVN : IsOpen V_N) {p : R3} (hpD : p ∈ V_D) (hpN : p ∈ V_N) (hp : IsBoxBdryPoint L p)
    {S : Set R3} (hS : IsOpen S) (hpS : p ∈ S) :
    ∃ K : ℝ, 0 < K ∧ ∀ (γ₁ γ₂ : R3 → ℝ) (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
      (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) (ε : ℝ),
      HolderGradient L Λ M β γ₁ → HolderGradient L Λ M β γ₂ →
      (∃ (a : ℝ) (l : R3 →L[ℝ] ℝ), ∀ x ∈ S, √(γ₁ x) = a + l x) →
      (∃ (a : ℝ) (l : R3 →L[ℝ] ℝ), ∀ x ∈ S, √(γ₂ x) = a + l x) → 0 < ε → ε ≤ 1 →
      LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N ε →
      ∀ x ∈ S ∩ closedBox L, |γ₁ x - γ₂ x| ≤ K * ε ^ (β / (1 + β)) := by
  obtain ⟨K₀, hK₀, H⟩ := boundary_gradient_sub_le (Λ := Λ) hL hc hcC hM hβ hβ1 hVD hVN hpD hpN hp
  have hC : 0 < C := hc.trans_le hcC
  set m := √c with hm_def
  have hm : 0 < m := Real.sqrt_pos.2 hc
  refine ⟨2 * √C * (1 / m + (K₀ / m + Λ / m ^ 3) * (2 * L)), by positivity,
    fun γ₁ γ₂ hγ₁ hγ₂ hb₁ hb₂ ε h₁ h₂ ⟨a₁, l₁, hl₁⟩ ⟨a₂, l₂, hl₂⟩ hε hε1 hdata x hx => ?_⟩
  have hgrad := H γ₁ γ₂ hγ₁ hγ₂ hb₁ hb₂ ε h₁ h₂ hε hε1 hdata
  have hval := boundary_value_abs_sub_le hL hc hγ₁ hγ₂ hb₁ hb₂ hVD hVN hε.le hdata hpD hpN hp
  set θ := β / (1 + β) with hθ_def
  have hεθ : ε ≤ ε ^ θ := by
    calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hε hε1
        ((div_le_one (by linarith)).2 (by linarith))
  have hpos₁ : ∀ x, 0 < γ₁ x := fun x => hc.trans_le (hb₁ x).1
  have hpos₂ : ∀ x, 0 < γ₂ x := fun x => hc.trans_le (hb₂ x).1
  have q₁ := sqrt_eq_of_affine h₁.contDiff hpos₁ hS hpS hl₁ hx.1
  have q₂ := sqrt_eq_of_affine h₂.contDiff hpos₂ hS hpS hl₂ hx.1
  have hdiff : ∀ z, γ₁ z - γ₂ z = (√(γ₁ z) - √(γ₂ z)) * (√(γ₁ z) + √(γ₂ z)) := fun z => by
    have e1 := Real.mul_self_sqrt (hpos₁ z).le
    have e2 := Real.mul_self_sqrt (hpos₂ z).le
    linear_combination e2 - e1
  set s₁ := √(γ₁ p) with hs₁_def
  set s₂ := √(γ₂ p) with hs₂_def
  have hs₁ : m ≤ s₁ := Real.sqrt_le_sqrt (hb₁ p).1
  have hs₂ : m ≤ s₂ := Real.sqrt_le_sqrt (hb₂ p).1
  have hs₁0 : 0 < s₁ := hm.trans_le hs₁
  have hs₂0 : 0 < s₂ := hm.trans_le hs₂
  -- the two values at `p`
  have d1 : |s₁ - s₂| ≤ ε / m := by
    rw [le_div_iff₀ hm]
    refine le_trans ?_ hval
    rw [hdiff p, abs_mul, abs_of_pos (a := s₁ + s₂) (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  -- the two slopes
  set l := (1 / (2 * s₁)) • fderiv ℝ γ₁ p - (1 / (2 * s₂)) • fderiv ℝ γ₂ p with hl_def
  have d2 : ‖l‖ ≤ K₀ * ε ^ θ / m + Λ * (ε / m) / m ^ 2 := by
    have e : l = (1 / (2 * s₁)) • (fderiv ℝ γ₁ p - fderiv ℝ γ₂ p) +
        ((s₂ - s₁) / (2 * s₁ * s₂)) • fderiv ℝ γ₂ p := by
      have : (s₂ - s₁) / (2 * s₁ * s₂) = 1 / (2 * s₁) - 1 / (2 * s₂) := by field_simp
      rw [hl_def, this]; module
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div_mul_eq_div]
      exact div_le_div₀ (by positivity) hgrad hm (by linarith)
    · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (a := 2 * s₁ * s₂) (by positivity),
        abs_sub_comm, div_mul_eq_mul_div, mul_comm Λ]
      refine div_le_div₀ (by positivity) (mul_le_mul d1 (h₂.grad p hp.1) (norm_nonneg _)
        (by positivity)) (by positivity) ?_
      nlinarith [mul_le_mul hs₁ hs₂ hm.le hs₁0.le]
  have hxp : ‖x - p‖ ≤ 2 * L := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hq : ∀ a, ‖(x - p) a‖ ^ 2 ≤ L ^ 2 := fun a => by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have h1 := abs_le.1 (hx.2 a)
      have h2 := abs_le.1 (hp.1 a)
      rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    nlinarith [hq 0, hq 1, hq 2, sq_nonneg L]
  have d3 : |√(γ₁ x) - √(γ₂ x)| ≤ (1 / m + (K₀ / m + Λ / m ^ 3) * (2 * L)) * ε ^ θ := by
    have e : √(γ₁ x) - √(γ₂ x) = (s₁ - s₂) + l (x - p) := by
      rw [q₁, q₂, hl_def]; simp only [sub_apply, smul_apply, smul_eq_mul]; ring
    rw [e]
    calc _ ≤ |s₁ - s₂| + ‖l‖ * ‖x - p‖ :=
          (abs_add_le _ _).trans (add_le_add le_rfl (l.le_opNorm _))
      _ ≤ ε ^ θ / m + (K₀ * ε ^ θ / m + Λ * (ε ^ θ / m) / m ^ 2) * (2 * L) := by
          have d1' : |s₁ - s₂| ≤ ε ^ θ / m := d1.trans (by gcongr)
          have d2' : ‖l‖ ≤ K₀ * ε ^ θ / m + Λ * (ε ^ θ / m) / m ^ 2 := d2.trans (by gcongr)
          gcongr
      _ = _ := by field_simp
  have hsum : √(γ₁ x) + √(γ₂ x) ≤ 2 * √C := by
    linarith [Real.sqrt_le_sqrt (hb₁ x).2, Real.sqrt_le_sqrt (hb₂ x).2]
  rw [hdiff x, abs_mul, abs_of_nonneg (a := √(γ₁ x) + √(γ₂ x)) (by positivity)]
  calc _ ≤ _ := mul_le_mul d3 hsum (by positivity) (by positivity)
    _ = _ := by ring

/-- The hypotheses of `affine_layer_sub_le` are met by a conductivity that is not constant in the
layer: `√γ = 4L + x₀` in the ball of radius `2L`, which contains the closed box. -/
theorem affine_layer_witness {L : ℝ} (hL : 0 < L) : ∃ γ : R3 → ℝ, Continuous γ ∧
    (∀ x, L ^ 2 ≤ γ x ∧ γ x ≤ (7 * L) ^ 2) ∧ HolderGradient L (10 * L) 2 1 γ ∧
    closedBox L ⊆ ball 0 (2 * L) ∧ ∀ x ∈ ball (0 : R3) (2 * L), √(γ x) = 4 * L + x 0 := by
  let χ : ContDiffBump (0 : R3) := ⟨2 * L, 3 * L, by linarith, by linarith⟩
  let π : R3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hπ : ∀ x, π x = x 0 := fun x => rfl
  have hπn : ‖π‖ ≤ 1 := π.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul, hπ]; exact PiLp.norm_apply_le x 0
  let u : R3 → ℝ := fun x => 4 * L + χ x * π x
  have hu : ContDiff ℝ 1 u := contDiff_const.add (χ.contDiff.mul π.contDiff)
  have hb : ∀ x, |χ x * π x| ≤ 3 * L := fun x => by
    rcases lt_or_ge ‖x‖ (3 * L) with h | h
    · rw [abs_mul, abs_of_nonneg χ.nonneg]
      refine (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans ?_
      exact (PiLp.norm_apply_le x 0).trans h.le
    · have : χ x = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact h)
      rw [this, zero_mul, abs_zero]; linarith
  have hub : ∀ x, L ≤ u x ∧ u x ≤ 7 * L := fun x => by
    have := abs_le.1 (hb x); simp only [u]; constructor <;> linarith [this.1, this.2]
  have heq : ∀ x ∈ ball (0 : R3) (2 * L), u x = 4 * L + π x := fun x hx => by
    simp only [u, χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]
  have hbox : closedBox L ⊆ ball 0 (2 * L) := fun x hx => by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt (abs_le_of_sq_le_sq' (b := 3 / 2 * L) ?_ (by linarith)).2 (by linarith)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hq : ∀ a, ‖x a‖ ^ 2 ≤ (L / 2) ^ 2 := fun a => pow_le_pow_left₀ (norm_nonneg _) (hx a) 2
    nlinarith [hq 0, hq 1, hq 2, sq_nonneg L]
  have hd : ∀ x ∈ closedBox L, fderiv ℝ (fun x => u x ^ 2) x = (2 * (4 * L + π x)) • π :=
    fun x hx => by
    have h1 : (fun x => u x ^ 2) =ᶠ[𝓝 x] fun x => (4 * L + π x) ^ 2 := by
      filter_upwards [isOpen_ball.mem_nhds (hbox hx)] with z hz
      rw [heq z hz]
    rw [h1.fderiv_eq, ((π.hasFDerivAt.const_add (4 * L)).pow 2).fderiv]
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
    norm_num
  refine ⟨fun x => u x ^ 2, hu.continuous.pow 2, fun x => ⟨?_, ?_⟩,
    ⟨hu.pow 2, fun x hx => ?_, fun x hx z hz => ?_⟩, hbox, fun x hx => ?_⟩
  · exact pow_le_pow_left₀ hL.le (hub x).1 2
  · exact pow_le_pow_left₀ (hL.le.trans (hub x).1) (hub x).2 2
  · rw [hd x hx, norm_smul, Real.norm_eq_abs]
    have h1 := abs_le.1 (hx 0)
    rw [← hπ] at h1
    refine (mul_le_of_le_one_right (abs_nonneg _) hπn).trans ?_
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  · have e : (2 * (4 * L + π x)) • π - (2 * (4 * L + π z)) • π = (2 * π (x - z)) • π := by
      rw [map_sub]; module
    rw [hd x hx, hd z hz, e, norm_smul, Real.norm_eq_abs, Real.rpow_one, abs_mul, abs_two]
    refine (mul_le_of_le_one_right (by positivity) hπn).trans ?_
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - z) 0) zero_le_two
  · rw [Real.sqrt_sq (hL.le.trans (hub x).1), heq x hx, hπ]

end MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D
