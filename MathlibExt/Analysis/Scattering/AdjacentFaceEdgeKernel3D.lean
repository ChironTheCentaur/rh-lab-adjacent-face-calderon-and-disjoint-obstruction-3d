/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.EdgeDtNKernel3D
public import MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D

/-!
# Adjacent-face Calderón: edge kernel scaling and the swapped-face lift (AH106a P6)

Two tools for the assembly of adjacent-face uniqueness.

* `kerN_zero_scale`: the edge kernel at pole height `0`,
  `kerN c b 0 x w = 6 (b − x₁)(w₀ − c) / |x − (w₀, b, w₂)|⁵`, is homogeneous of degree `−3`
  about any point of the edge `{x₀ = c, x₁ = b}`: `K(e + t u, f + t v) = K(e + u, f + v) / t³`.
* `lapR_comp_swap01` and `exists_abs_lapR_liftS_swap_le`: the coordinate Laplacian commutes with
  the swap `x₀ ↔ x₁`, so the bound `|Δ(lift_s g)| ≤ M ∫|g|` of `exists_abs_lapR_liftS_le` holds for
  the lift composed with the swap, which lives on the other face. This is the output-side test of
  step B of the assembly (`‖Δh‖_{L²}` controlled by `∫|h̃|`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D

open MeasureTheory Filter Topology
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D
open MathlibExt.Analysis.Scattering.EdgeDipoleImages3D
open MathlibExt.Analysis.Scattering.EdgeDtNKernel3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open scoped RealInnerProductSpace

/-! ## The swap `x₀ ↔ x₁` -/

section Swap

/-- The coordinate swap `x₀ ↔ x₁`: the cube symmetry `faceIso 1 true`, so the pairing is invariant
under it (`AnyFaceTinyPatchLogStability3D.weakAnisoDtNPairing_pullback`). -/
abbrev swap01 : R3 ≃ₗᵢ[ℝ] R3 := faceIso 1 true

theorem swap01_apply (x : R3) (i : Fin 3) : swap01 x i = x (Equiv.swap 0 1 i) := by
  simp [swap01, faceIso]

theorem swap01_swap01 (x : R3) : swap01 (swap01 x) = x := by
  ext i; simp [swap01_apply]

theorem swap01_single (j : Fin 3) :
    swap01 (EuclideanSpace.single j (1 : ℝ)) = EuclideanSpace.single (Equiv.swap 0 1 j) 1 := by
  ext i
  simp only [swap01_apply, PiLp.single_apply, Equiv.swap_apply_eq_iff]

theorem gradVec_comp_swap01 (f : R3 → ℝ) (x : R3) (j : Fin 3) :
    gradVec (f ∘ swap01) x j = gradVec f (swap01 x) (Equiv.swap 0 1 j) := by
  unfold gradVec
  have h := swap01.toContinuousLinearEquiv.comp_right_fderiv (𝕜 := ℝ) (f := f) (x := x)
  change fderiv ℝ (f ∘ swap01.toContinuousLinearEquiv) x _ = _
  rw [h, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (swap01 x) (swap01 (EuclideanSpace.single j 1)) = _
  rw [swap01_single]

/-- The coordinate Laplacian commutes with the swap `x₀ ↔ x₁`. -/
theorem lapR_comp_swap01 (f : R3 → ℝ) (x : R3) : lapR (f ∘ swap01) x = lapR f (swap01 x) := by
  unfold lapR
  have e : ∀ j, (fun z => gradVec (f ∘ swap01) z j) =
      (fun y => gradVec f y (Equiv.swap 0 1 j)) ∘ swap01 := fun j => by
    funext z; exact gradVec_comp_swap01 f z j
  simp_rw [e, gradVec_comp_swap01]
  exact Equiv.sum_comp (Equiv.swap (0 : Fin 3) 1)
    (fun i => gradVec (fun y => gradVec f y i) (swap01 x) i)

/-- The swap maps the box onto itself. -/
theorem swap01_mem_boxSetND {L : ℝ} {x : R3} (hx : x ∈ boxSetND b3 L) :
    swap01 x ∈ boxSetND b3 L := by
  intro j
  have := hx (Equiv.swap 0 1 j)
  simp only [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one,
    one_mul] at this ⊢
  rwa [swap01_apply]

/-- **The swapped-face lift.** Under the hypotheses of `exists_abs_lapR_liftS_le`, the lift
composed with the swap `x₀ ↔ x₁` (a lift of the datum to the face `{x₀ = L/2}`) also has
`|Δ(lift_s g ∘ swap)| ≤ M ∫|g|` on the cube, uniformly in `s ∈ (0, 1]`. -/
theorem exists_abs_lapR_liftS_swap_le {L δ : ℝ} {k : Set (ℝ × ℝ)} (hk : IsCompact k)
    (hkc : ∀ w ∈ k, w.1 < L / 2) (hδ : 0 < δ) {ψ : R3 → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ1 : ∀ y, ∀ w ∈ k, ‖y - facePt (L / 2) w‖ < δ → ψ y = 1) :
    ∃ M, 0 ≤ M ∧ ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ k → ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ boxSetND b3 L,
        |lapR (liftS (L / 2) (L / 2) s g ψ ∘ swap01) x| ≤ M * ∫ w, |g w| := by
  obtain ⟨M, hM, H⟩ := exists_abs_lapR_liftS_le hk hkc hδ hψ hψ1
  refine ⟨M, hM, fun g hg hgc hgk s hs x hx => ?_⟩
  rw [lapR_comp_swap01]
  exact H g hg hgc hgk s hs _ (swap01_mem_boxSetND hx)

end Swap

/-! ## Homogeneity of the edge kernel -/

section Scale

theorem facePt_add_smul (b t : ℝ) (f v : ℝ × ℝ) :
    facePt b (f + t • v) = facePt b f + t • facePt 0 v := by
  ext i; fin_cases i <;> simp [facePt]

/-- **The edge kernel is homogeneous of degree `−3`** about a point `e = facePt b f` of the edge
`{x₀ = c, x₁ = b}` (`f.1 = c`). -/
theorem kerN_zero_scale {c b : ℝ} {f : ℝ × ℝ} (hf : f.1 = c) (u : R3) (v : ℝ × ℝ) {t : ℝ}
    (ht : 0 < t) :
    kerN c b 0 (facePt b f + t • u) (f + t • v) = kerN c b 0 (facePt b f + u) (f + v) / t ^ 3 := by
  have hd : ∀ τ : ℝ, facePt b f + τ • u - facePt (b + 0) (f + τ • v) = τ • (u - facePt 0 v) :=
    fun τ => by rw [add_zero, facePt_add_smul, smul_sub]; abel
  have hd1 := hd 1
  simp only [one_smul] at hd1
  unfold kerN
  rw [hd, hd1, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have c1 : ∀ τ : ℝ, (facePt b f + τ • u) 1 = b + τ * u 1 := fun τ => by simp
  have c2 : ∀ τ : ℝ, (f + τ • v).1 = c + τ * v.1 := fun τ => by simp [hf]
  have c1' : (facePt b f + u) 1 = b + u 1 := by simp
  have c2' : (f + v).1 = c + v.1 := by simp [hf]
  rw [c1, c2, c1', c2']
  set N := ‖u - facePt 0 v‖
  by_cases hN : N = 0
  · simp [hN]
  · field_simp
    ring

/-- The point `(L/2, y₁, y₂)` of the face `{x₀ = L/2}`: the swap of `facePt (L/2) y`. -/
def xN (L : ℝ) (y : ℝ × ℝ) : R3 := swap01 (facePt (L / 2) y)

@[simp] theorem xN_zero (L : ℝ) (y : ℝ × ℝ) : xN L y 0 = L / 2 := by simp [xN, swap01_apply]
@[simp] theorem xN_one (L : ℝ) (y : ℝ × ℝ) : xN L y 1 = y.1 := by simp [xN, swap01_apply]
@[simp] theorem xN_two (L : ℝ) (y : ℝ × ℝ) : xN L y 2 = y.2 := by
  simp [xN, swap01_apply, Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide)
    (show (2 : Fin 3) ≠ 1 by decide)]

theorem xN_add_smul (L t : ℝ) (y v : ℝ × ℝ) :
    xN L (y + t • v) = xN L y + t • swap01 (facePt 0 v) := by
  simp only [xN, facePt_add_smul, map_add, map_smul]

/-- The edge point `(L/2, L/2, z)` seen from both faces. -/
theorem xN_edge (L z : ℝ) : xN L (L / 2, z) = facePt (L / 2) (L / 2, z) := by
  ext i; fin_cases i <;> simp

/-- Off the edge the kernel does not vanish. -/
theorem kerN_ne_zero {c b : ℝ} {x : R3} {w : ℝ × ℝ} (hx0 : x 0 = c) (hx : x 1 < b)
    (hw : w.1 < c) : kerN c b 0 x w ≠ 0 := by
  unfold kerN
  have hne : x - facePt (b + 0) w ≠ 0 := fun h => by
    have := congrArg (fun y : R3 => y 0) h
    simp [hx0] at this
    linarith
  have hN : ‖x - facePt (b + 0) w‖ ≠ 0 := norm_ne_zero_iff.2 hne
  refine div_ne_zero ?_ (pow_ne_zero 5 hN)
  refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_ <;> linarith

/-- The kernel seen in the face coordinates of both faces, scaled about the edge point. -/
theorem kerN_xN_scale (L z : ℝ) (u v : ℝ × ℝ) {t : ℝ} (ht : 0 < t) :
    kerN (L / 2) (L / 2) 0 (xN L ((L / 2, z) + t • u)) ((L / 2, z) + t • v) =
      kerN (L / 2) (L / 2) 0 (xN L ((L / 2, z) + u)) ((L / 2, z) + v) / t ^ 3 := by
  have h1 := xN_add_smul L t (L / 2, z) u
  have h2 := xN_add_smul L 1 (L / 2, z) u
  rw [one_smul, one_smul] at h2
  rw [h1, h2, xN_edge]
  have := kerN_zero_scale (c := L / 2) (b := L / 2) (f := (L / 2, z)) rfl
    (swap01 (facePt 0 u)) v ht
  exact this

end Scale

end MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D
