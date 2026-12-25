/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.PDE.WeylLemmaBall
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Odd reflection across a coordinate hyperplane and weak harmonicity

For a coordinate hyperplane `{x_k = c}` in `ℝᵈ` let `ρ` be the reflection across it and
`H = {x_k ≤ c}`. For a function `u` the odd reflection is
`ũ = 1_H u - 1_{ρ H} (u ∘ ρ)` (it vanishes on the hyperplane). The main identity is
`∫ ũ Δφ = ∫ 1_H u Δ(φ - φ ∘ ρ)`, so `ũ` is weakly harmonic in a ball as soon as `u` is
weakly harmonic in `H` against the odd test functions `φ - φ ∘ ρ`. This is the step behind the
Schwarz reflection principle for weak solutions with zero trace on a flat face.

## Results

* `coordReflect`, `coordReflect_apply_self`, `coordReflect_apply_ne`, `coordReflect_coordReflect`.
* `measurePreserving_coordReflect`.
* `laplacian_comp_coordReflect`: `Δ (f ∘ ρ) = (Δ f) ∘ ρ` for `f ∈ C²`.
* `integral_oddRefl_mul_laplacian`: the identity above.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Set Filter Topology Laplacian
open scoped ContDiff RealInnerProductSpace

namespace MathlibExt.Analysis.PDE.CoordReflectWeyl

variable {d : ℕ}

local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The linear coordinate flip `x ↦ x - 2 x_k e_k`. -/
def coordFlipFun (k : Fin d) (x : Rd) : Rd := x - (2 * x k) • EuclideanSpace.single k (1 : ℝ)

theorem coordFlipFun_apply (k : Fin d) (x : Rd) (j : Fin d) :
    coordFlipFun k x j = if j = k then - x j else x j := by
  unfold coordFlipFun
  by_cases h : j = k
  · subst h; simp; ring
  · simp [h]

theorem norm_coordFlipFun (k : Fin d) (x : Rd) : ‖coordFlipFun k x‖ = ‖x‖ := by
  have h : ‖coordFlipFun k x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coordFlipFun_apply]
    split_ifs <;> simp
  have h1 := norm_nonneg (coordFlipFun k x)
  have h2 := norm_nonneg x
  nlinarith

theorem coordFlipFun_involutive (k : Fin d) (x : Rd) : coordFlipFun k (coordFlipFun k x) = x := by
  ext j
  rw [coordFlipFun_apply, coordFlipFun_apply]
  split_ifs <;> simp

/-- The coordinate flip as a linear isometry equivalence. -/
def coordFlip (k : Fin d) : Rd ≃ₗᵢ[ℝ] Rd where
  toFun := coordFlipFun k
  invFun := coordFlipFun k
  map_add' x y := by ext j; simp only [coordFlipFun_apply, PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext j; simp only [coordFlipFun_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  left_inv := coordFlipFun_involutive k
  right_inv := coordFlipFun_involutive k
  norm_map' := norm_coordFlipFun k

theorem coordFlip_apply (k : Fin d) (x : Rd) : coordFlip k x = coordFlipFun k x := rfl

/-- Reflection across the hyperplane `{x_k = c}`. -/
def coordReflect (k : Fin d) (c : ℝ) (x : Rd) : Rd :=
  coordFlip k x + (2 * c) • EuclideanSpace.single k (1 : ℝ)

theorem coordReflect_apply (k : Fin d) (c : ℝ) (x : Rd) (j : Fin d) :
    coordReflect k c x j = if j = k then 2 * c - x j else x j := by
  unfold coordReflect
  rw [PiLp.add_apply, coordFlip_apply, coordFlipFun_apply]
  by_cases h : j = k
  · subst h; simp; ring
  · simp [h]

@[simp] theorem coordReflect_apply_self (k : Fin d) (c : ℝ) (x : Rd) :
    coordReflect k c x k = 2 * c - x k := by
  rw [coordReflect_apply, ite_eq_left_iff.mpr (fun h => absurd rfl h)]

theorem coordReflect_apply_ne {k j : Fin d} (h : j ≠ k) (c : ℝ) (x : Rd) :
    coordReflect k c x j = x j := by
  rw [coordReflect_apply, ite_eq_right_iff.mpr (fun h' => absurd h' h)]

@[simp] theorem coordReflect_coordReflect (k : Fin d) (c : ℝ) (x : Rd) :
    coordReflect k c (coordReflect k c x) = x := by
  ext j
  rw [coordReflect_apply, coordReflect_apply]
  split_ifs with h
  · ring
  · rfl

theorem coordReflect_eq_self_iff {k : Fin d} {c : ℝ} {x : Rd} :
    coordReflect k c x = x ↔ x k = c := by
  constructor
  · intro h
    have := congrArg (fun y : Rd => y k) h
    simp only [coordReflect_apply_self] at this
    linarith
  · intro h
    ext j
    rw [coordReflect_apply]
    split_ifs with hj
    · subst hj; rw [h]; ring
    · rfl

theorem coordReflect_comm {k k' : Fin d} (hk : k ≠ k') (c c' : ℝ) (x : Rd) :
    coordReflect k c (coordReflect k' c' x) = coordReflect k' c' (coordReflect k c x) := by
  ext j
  simp only [coordReflect_apply]
  by_cases h1 : j = k
  · subst h1; simp [hk]
  · by_cases h2 : j = k'
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem dist_coordReflect (k : Fin d) (c : ℝ) (x y : Rd) :
    dist (coordReflect k c x) (coordReflect k c y) = dist x y := by
  unfold coordReflect
  rw [dist_add_right, LinearIsometryEquiv.dist_map]

theorem continuous_coordReflect (k : Fin d) (c : ℝ) : Continuous (coordReflect k c) :=
  (coordFlip k).continuous.add continuous_const

theorem contDiff_coordReflect (k : Fin d) (c : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (coordReflect k c) :=
  (coordFlip k).toContinuousLinearEquiv.contDiff.add contDiff_const

/-- The reflection as a measurable equivalence. -/
def coordReflectEquiv (k : Fin d) (c : ℝ) : Rd ≃ᵐ Rd where
  toFun := coordReflect k c
  invFun := coordReflect k c
  left_inv := coordReflect_coordReflect k c
  right_inv := coordReflect_coordReflect k c
  measurable_toFun := (continuous_coordReflect k c).measurable
  measurable_invFun := (continuous_coordReflect k c).measurable

/-- The reflection as a homeomorphism. -/
def coordReflectHomeo (k : Fin d) (c : ℝ) : Rd ≃ₜ Rd where
  toEquiv := (coordReflectEquiv k c).toEquiv
  continuous_toFun := continuous_coordReflect k c
  continuous_invFun := continuous_coordReflect k c

theorem measurePreserving_coordReflect (k : Fin d) (c : ℝ) :
    MeasurePreserving (coordReflect k c) volume volume := by
  have h1 := (coordFlip k).measurePreserving
  have h2 := measurePreserving_add_right (volume : Measure Rd)
    ((2 * c) • EuclideanSpace.single k (1 : ℝ))
  exact h2.comp h1

theorem integral_comp_coordReflect (k : Fin d) (c : ℝ) (F : Rd → ℝ) :
    ∫ x, F (coordReflect k c x) = ∫ x, F x :=
  (measurePreserving_coordReflect k c).integral_comp (coordReflectEquiv k c).measurableEmbedding F

/-- `Δ (f ∘ A + b) = (Δ f) ∘ (A + b)` for a linear isometry `A`. -/
theorem laplacian_comp_affineIsometry (A : Rd ≃ₗᵢ[ℝ] Rd) (b : Rd) {f : Rd → ℝ}
    (hf : ContDiff ℝ 2 f) (x : Rd) :
    Δ (fun y => f (A y + b)) x = Δ f (A x + b) := by
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (e.map A)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfb : ContDiff ℝ 2 (fun z => f (z + b)) := hf.comp (contDiff_id.add contDiff_const)
  have hcomp : (fun y => f (A y + b)) = (fun z => f (z + b)) ∘
      (A.toContinuousLinearEquiv : Rd →L[ℝ] Rd) := rfl
  rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right _ hfb x le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_right]
  congr 1
  funext j
  fin_cases j <;> simp [OrthonormalBasis.map_apply]

theorem laplacian_comp_coordReflect (k : Fin d) (c : ℝ) {f : Rd → ℝ} (hf : ContDiff ℝ 2 f)
    (x : Rd) : Δ (fun y => f (coordReflect k c y)) x = Δ f (coordReflect k c x) :=
  laplacian_comp_affineIsometry (coordFlip k) _ hf x

/-- The closed half-space `{x_k ≤ c}`. -/
def lowerHalf (k : Fin d) (c : ℝ) : Set Rd := {x | x k ≤ c}

theorem measurableSet_lowerHalf (k : Fin d) (c : ℝ) : MeasurableSet (lowerHalf k c) :=
  measurableSet_le (measurable_pi_apply k |>.comp (PiLp.continuous_ofLp 2 _).measurable)
    measurable_const

theorem coordReflect_mem_lowerHalf_iff {k : Fin d} {c : ℝ} {x : Rd} :
    coordReflect k c x ∈ lowerHalf k c ↔ c ≤ x k := by
  simp only [lowerHalf, mem_ofPred_eq, coordReflect_apply_self]
  constructor <;> intro h <;> linarith

/-- The odd reflection of `u` across `{x_k = c}`: `u` on `{x_k ≤ c}`, `-u ∘ ρ` on `{x_k ≥ c}`. -/
def oddRefl (k : Fin d) (c : ℝ) (u : Rd → ℝ) (x : Rd) : ℝ :=
  (lowerHalf k c).indicator u x -
    (lowerHalf k c).indicator u (coordReflect k c x)

theorem oddRefl_comp (k : Fin d) (c : ℝ) (u : Rd → ℝ) (x : Rd) :
    oddRefl k c u (coordReflect k c x) = - oddRefl k c u x := by
  unfold oddRefl; rw [coordReflect_coordReflect]; ring

theorem oddRefl_of_eq {k : Fin d} {c : ℝ} (u : Rd → ℝ) {x : Rd} (hx : x k = c) :
    oddRefl k c u x = 0 := by
  unfold oddRefl; rw [coordReflect_eq_self_iff.2 hx, sub_self]

theorem oddRefl_of_lt {k : Fin d} {c : ℝ} (u : Rd → ℝ) {x : Rd} (hx : x k < c) :
    oddRefl k c u x = u x := by
  unfold oddRefl
  rw [indicator_of_mem (show x ∈ lowerHalf k c from hx.le),
    indicator_of_notMem (fun h => by rw [coordReflect_mem_lowerHalf_iff] at h; linarith), sub_zero]

/-- **The reflection identity.** `∫ ũ Δφ = ∫ 1_H u Δ(φ - φ ∘ ρ)`. -/
theorem integral_oddRefl_mul_laplacian (k : Fin d) (c : ℝ) {u : Rd → ℝ} {φ : Rd → ℝ}
    (hφ : ContDiff ℝ 2 φ)
    (hint : Integrable (fun x => (lowerHalf k c).indicator u x * Δ φ x))
    (hint' : Integrable (fun x => (lowerHalf k c).indicator u x * Δ φ (coordReflect k c x))) :
    ∫ x, oddRefl k c u x * Δ φ x =
      ∫ x, (lowerHalf k c).indicator u x * Δ (fun y => φ y - φ (coordReflect k c y)) x := by
  have hφρ : ContDiff ℝ 2 (fun y => φ (coordReflect k c y)) := hφ.comp (contDiff_coordReflect k c)
  have hlap : ∀ x, Δ (fun y => φ y - φ (coordReflect k c y)) x =
      Δ φ x - Δ φ (coordReflect k c x) := fun x => by
    rw [show (fun y => φ y - φ (coordReflect k c y)) = φ - fun y => φ (coordReflect k c y) from rfl,
      ContDiffAt.laplacian_sub (hφ.contDiffAt) (hφρ.contDiffAt), laplacian_comp_coordReflect k c hφ]
  -- the reflected half
  have hrefl : ∫ x, (lowerHalf k c).indicator u (coordReflect k c x) * Δ φ x =
      ∫ x, (lowerHalf k c).indicator u x * Δ φ (coordReflect k c x) := by
    rw [← integral_comp_coordReflect k c
      (fun x => (lowerHalf k c).indicator u x * Δ φ (coordReflect k c x))]
    simp only [coordReflect_coordReflect]
  have hint'' : Integrable (fun x => (lowerHalf k c).indicator u (coordReflect k c x) * Δ φ x) := by
    have := (measurePreserving_coordReflect k c).integrable_comp_emb
      (coordReflectEquiv k c).measurableEmbedding |>.2 hint'
    simpa [Function.comp_def, coordReflect_coordReflect] using this
  simp_rw [hlap, mul_sub]
  rw [integral_sub hint hint', ← hrefl, ← integral_sub hint hint'']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [oddRefl]; ring

end MathlibExt.Analysis.PDE.CoordReflectWeyl
