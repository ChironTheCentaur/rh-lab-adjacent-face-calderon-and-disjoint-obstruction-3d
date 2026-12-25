/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D

/-!
# Adjacent-face Calderón: logarithmic stability across an unknown affine layer (PS-ADJ)

Quantitative version of `AdjacentFaceKernelBound3D.adjacent_face_calderon_unique`. Inputs on a
half-disc of the face `x₁ = L/2`, outputs on a half-disc of the adjacent face `x₀ = L/2`, both at
the edge point `(L/2, L/2, z)` (they may be disjoint); `√γ` affine with unknown coefficients near
the boundary, arbitrary core. Data that agree up to `ε` give
`|γ₁ x - γ₂ x| ≤ K (log (1/ε))^{-(2/5)·2α/(2α+3)}` on the closed box, the exponent of rung 8.

Route (paper proof `PS-ADJ/PAPER_PROOF_STABILITY.md`):
* `abs_quadratic_one_le`: a quadratic sampled at `τ, 2τ, 3τ` (Lagrange).
* `abs_coeff_sub_le_of_product_close`: products `s₁s₁ − s₂s₂` small on the two discs ⇒ the affine
  coefficients are close (quantitative S5).
* `exists_pairing_edge_formula_unif`, `exists_edgeF_product_bound_noisy`: step A with the constant
  uniform over the class, and with noisy data.
* scaled approximate identity near the edge (uniform Lipschitz bound of the scaled kernel) and the
  Hölder bound `|s₁s₁ − s₂s₂| ≤ K ε^{1/24}` on the two discs.
* `adjacent_face_calderon_log_stability`: rung 7 (`full_data_of_patches`) on two small balls, then
  rung 8 (`affine_layer_log_stability_3D`) with the whole boundary.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AdjacentFaceStability3D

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

/-! ## Two elementary quantitative lemmas -/

section Elementary

theorem abs_quadratic_one_le {c₀ c₁ c₂ E τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (h1 : |c₀ + c₁ * τ + c₂ * τ ^ 2| ≤ E) (h2 : |c₀ + c₁ * (2 * τ) + c₂ * (2 * τ) ^ 2| ≤ E)
    (h3 : |c₀ + c₁ * (3 * τ) + c₂ * (3 * τ) ^ 2| ≤ E) :
    |c₀ + c₁ + c₂| ≤ 17 * E / τ ^ 2 := by
  have hτ2 : 0 < τ ^ 2 := by positivity
  rw [le_div_iff₀ hτ2]
  have a0 : |c₀| ≤ 7 * E := by
    have e : c₀ = 3 * (c₀ + c₁ * τ + c₂ * τ ^ 2) - 3 * (c₀ + c₁ * (2 * τ) + c₂ * (2 * τ) ^ 2)
        + (c₀ + c₁ * (3 * τ) + c₂ * (3 * τ) ^ 2) := by ring
    rw [e]; rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
  have a1 : |c₁ * τ| ≤ 8 * E := by
    have e : c₁ * τ = (-5 * (c₀ + c₁ * τ + c₂ * τ ^ 2) + 8 * (c₀ + c₁ * (2 * τ) + c₂ * (2 * τ) ^ 2)
        - 3 * (c₀ + c₁ * (3 * τ) + c₂ * (3 * τ) ^ 2)) / 2 := by ring
    rw [e]; rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
  have a2 : |c₂ * τ ^ 2| ≤ 2 * E := by
    have e : c₂ * τ ^ 2 = ((c₀ + c₁ * τ + c₂ * τ ^ 2) - 2 * (c₀ + c₁ * (2 * τ) + c₂ * (2 * τ) ^ 2)
        + (c₀ + c₁ * (3 * τ) + c₂ * (3 * τ) ^ 2)) / 2 := by ring
    rw [e]; rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
  have t2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ1
  calc |c₀ + c₁ + c₂| * τ ^ 2 = |c₀ * τ ^ 2 + τ * (c₁ * τ) + c₂ * τ ^ 2| := by
        rw [← abs_of_pos hτ2, ← abs_mul, abs_of_pos hτ2]; ring_nf
    _ ≤ |c₀ * τ ^ 2| + |τ * (c₁ * τ)| + |c₂ * τ ^ 2| := abs_add_three _ _ _
    _ ≤ 7 * E + 8 * E + 2 * E := by
        gcongr
        · rw [abs_mul, abs_of_pos hτ2]; nlinarith [abs_nonneg c₀]
        · rw [abs_mul, abs_of_pos hτ]; nlinarith [abs_nonneg (c₁ * τ)]
    _ = 17 * E := by ring

theorem affineFn_xN (a : ℝ) (l : Fin 3 → ℝ) (L : ℝ) (y : ℝ × ℝ) :
    affineFn a l (xN L y) = a + l 0 * (L / 2) + l 1 * y.1 + l 2 * y.2 := by
  simp [affineFn, Fin.sum_univ_three]; ring

theorem affineFn_facePt (a : ℝ) (l : Fin 3 → ℝ) (L : ℝ) (w : ℝ × ℝ) :
    affineFn a l (facePt (L / 2) w) = a + l 0 * w.1 + l 1 * (L / 2) + l 2 * w.2 := by
  simp [affineFn, Fin.sum_univ_three]; ring

/-- The constant of `abs_coeff_sub_le_of_product_close` for the slopes. -/
noncomputable def s5SlopeConst (ρ m A : ℝ) : ℝ :=
  32 / (m * ρ) + 64 * A / (m ^ 2 * ρ) + (A + A * (A / m)) * ((9 / m + 18 * A / m ^ 2) / m)

/-- The constant of `abs_coeff_sub_le_of_product_close` for the constant terms. -/
noncomputable def s5Const (L ρ m A : ℝ) : ℝ :=
  9 / m + A * ((9 / m + 18 * A / m ^ 2) / m) + 3 * (L / 2) * s5SlopeConst ρ m A

set_option maxHeartbeats 1600000 in
-- long chains of `field_simp`/`nlinarith` steps in one proof
/-- **S5, quantitative.** Two affine roots `sᵢ = affineFn aᵢ lᵢ` with values in `[m, A]` near the
edge point `(L/2, L/2, z)` on the two adjacent faces and slopes at most `A`: if the products
`s₁(x)s₁(w) − s₂(x)s₂(w)`, `x` on `{x₀ = L/2}`, `w` on `{x₁ = L/2}`, are at most `η` on the two
`ρ/8`-discs around `(L/2 − ρ/4, z)`, then the coefficients differ by at most a constant times `η`.
-/
theorem abs_coeff_sub_le_of_product_close {L z ρ m A η : ℝ} (hρ : 0 < ρ) (hm : 0 < m)
    (hzL : |z| ≤ L / 2) {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ} (hl₂ : ∀ j, |l₂ j| ≤ A)
    (hbN : ∀ y : ℝ × ℝ, dist y (L / 2 - ρ / 4, z) ≤ ρ / 4 →
      (m ≤ affineFn a₁ l₁ (xN L y) ∧ affineFn a₁ l₁ (xN L y) ≤ A) ∧
      (m ≤ affineFn a₂ l₂ (xN L y) ∧ affineFn a₂ l₂ (xN L y) ≤ A))
    (hbD : ∀ w : ℝ × ℝ, dist w (L / 2 - ρ / 4, z) ≤ ρ / 4 →
      (m ≤ affineFn a₁ l₁ (facePt (L / 2) w) ∧ affineFn a₁ l₁ (facePt (L / 2) w) ≤ A) ∧
      (m ≤ affineFn a₂ l₂ (facePt (L / 2) w) ∧ affineFn a₂ l₂ (facePt (L / 2) w) ≤ A))
    (hP : ∀ y w : ℝ × ℝ, dist y (L / 2 - ρ / 4, z) < ρ / 8 → dist w (L / 2 - ρ / 4, z) < ρ / 8 →
      |affineFn a₁ l₁ (xN L y) * affineFn a₁ l₁ (facePt (L / 2) w) -
        affineFn a₂ l₂ (xN L y) * affineFn a₂ l₂ (facePt (L / 2) w)| ≤ η) :
    |a₁ - a₂| ≤ s5Const L ρ m A * η ∧ ∀ j, |l₁ j - l₂ j| ≤ s5SlopeConst ρ m A * η := by
  set y₀ : ℝ × ℝ := (L / 2 - ρ / 4, z) with hy₀
  set r := ρ / 16 with hr
  have hr0 : 0 < r := by positivity
  -- the five sample points
  set y₁ : ℝ × ℝ := (L / 2 - ρ / 4 + r, z)
  set y₂ : ℝ × ℝ := (L / 2 - ρ / 4, z + r)
  set e : ℝ × ℝ := (L / 2, z)
  have d0 : dist y₀ y₀ = 0 := dist_self _
  have d1 : dist y₁ y₀ = r := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [y₁, y₀]
    rw [show L / 2 - ρ / 4 + r - (L / 2 - ρ / 4) = r by ring, sub_self, abs_zero, abs_of_pos hr0]
    exact max_eq_left hr0.le
  have d2 : dist y₂ y₀ = r := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [y₂, y₀]
    rw [show z + r - z = r by ring, sub_self, abs_zero, abs_of_pos hr0]
    exact max_eq_right hr0.le
  have de : dist e y₀ = ρ / 4 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [e, y₀]
    rw [show L / 2 - (L / 2 - ρ / 4) = ρ / 4 by ring, sub_self, abs_zero,
      abs_of_pos (by positivity : (0 : ℝ) < ρ / 4)]
    exact max_eq_left (by positivity)
  have lt8 : r < ρ / 8 := by rw [hr]; linarith
  have le4 : r ≤ ρ / 4 := by rw [hr]; linarith
  have z8 : (0 : ℝ) < ρ / 8 := by positivity
  -- abbreviations
  set S₁ : ℝ × ℝ → ℝ := fun y => affineFn a₁ l₁ (xN L y)
  set S₂ : ℝ × ℝ → ℝ := fun y => affineFn a₂ l₂ (xN L y)
  set T₁ : ℝ × ℝ → ℝ := fun w => affineFn a₁ l₁ (facePt (L / 2) w)
  set T₂ : ℝ × ℝ → ℝ := fun w => affineFn a₂ l₂ (facePt (L / 2) w)
  have hSe : ∀ i : Fin 2, True := fun _ => trivial
  have eS₁ : S₁ e = T₁ e := by simp only [S₁, T₁, affineFn_xN, affineFn_facePt, e]
  have eS₂ : S₂ e = T₂ e := by simp only [S₂, T₂, affineFn_xN, affineFn_facePt, e]
  obtain ⟨⟨hT1q, hT1q'⟩, ⟨hT2q, hT2q'⟩⟩ := hbD y₀ (by rw [d0]; positivity)
  obtain ⟨⟨hS1p, hS1p'⟩, ⟨hS2p, hS2p'⟩⟩ := hbN y₀ (by rw [d0]; positivity)
  obtain ⟨⟨hS1e, -⟩, ⟨hS2e, hS2e'⟩⟩ := hbN e de.le
  have hA : m ≤ A := hS2p.trans hS2p'
  have hA0 : 0 < A := hm.trans_le hA
  have hT1 : 0 < T₁ y₀ := hm.trans_le hT1q
  have hT2 : 0 < T₂ y₀ := hm.trans_le hT2q
  set κ := T₂ y₀ / T₁ y₀ with hκ
  have hκ0 : 0 < κ := div_pos hT2 hT1
  have hκlo : m / A ≤ κ := div_le_div₀ hT2.le hT2q hT1 hT1q'
  have hη : 0 ≤ η := (abs_nonneg _).trans (hP y₀ y₀ (by rw [d0]; exact z8) (by rw [d0]; exact z8))
  -- (i) f = S₁ - κ S₂ is small on the output disc
  have hf : ∀ y, dist y y₀ < ρ / 8 → |S₁ y - κ * S₂ y| ≤ η / m := by
    intro y hy
    have h := hP y y₀ hy (by rw [d0]; exact z8)
    have e1 : S₁ y - κ * S₂ y = (S₁ y * T₁ y₀ - S₂ y * T₂ y₀) / T₁ y₀ := by
      rw [hκ]; field_simp
    rw [e1, abs_div, abs_of_pos hT1, div_le_div_iff₀ hT1 hm]
    calc _ ≤ η * m := mul_le_mul_of_nonneg_right h hm.le
      _ ≤ η * T₁ y₀ := mul_le_mul_of_nonneg_left hT1q hη
  -- (ii) g = T₁ - T₂/κ is small on the input disc
  have hg : ∀ w, dist w y₀ < ρ / 8 → |T₁ w - T₂ w / κ| ≤ 2 * A * η / m ^ 2 := by
    intro w hw
    have h1 := hP y₀ w (by rw [d0]; exact z8) hw
    have h2 := hP y₀ y₀ (by rw [d0]; exact z8) (by rw [d0]; exact z8)
    obtain ⟨⟨hT1w, hT1w'⟩, -⟩ := hbD w (hw.le.trans (by linarith))
    have key : S₂ y₀ * (T₁ w * T₂ y₀ - T₂ w * T₁ y₀) =
        T₁ y₀ * (S₁ y₀ * T₁ w - S₂ y₀ * T₂ w) - T₁ w * (S₁ y₀ * T₁ y₀ - S₂ y₀ * T₂ y₀) := by ring
    have hS2 : 0 < S₂ y₀ := hm.trans_le hS2p
    have b1 : |T₁ w * T₂ y₀ - T₂ w * T₁ y₀| ≤ 2 * A * η / m := by
      rw [le_div_iff₀ hm]
      have : |S₂ y₀ * (T₁ w * T₂ y₀ - T₂ w * T₁ y₀)| ≤ 2 * A * η := by
        rw [key]
        calc _ ≤ |T₁ y₀ * (S₁ y₀ * T₁ w - S₂ y₀ * T₂ w)| + |T₁ w * (S₁ y₀ * T₁ y₀ - S₂ y₀ * T₂ y₀)|
            :=
              abs_sub _ _
          _ ≤ A * η + A * η := by
              rw [abs_mul, abs_mul, abs_of_pos hT1, abs_of_pos (hm.trans_le hT1w)]
              gcongr
          _ = 2 * A * η := by ring
      rw [abs_mul, abs_of_pos hS2] at this
      calc |T₁ w * T₂ y₀ - T₂ w * T₁ y₀| * m ≤ |T₁ w * T₂ y₀ - T₂ w * T₁ y₀| * S₂ y₀ :=
            mul_le_mul_of_nonneg_left hS2p (abs_nonneg _)
        _ ≤ 2 * A * η := by linarith
    have e1 : T₁ w - T₂ w / κ = (T₁ w * T₂ y₀ - T₂ w * T₁ y₀) / T₂ y₀ := by
      rw [hκ]; field_simp
    rw [e1, abs_div, abs_of_pos hT2, div_le_iff₀ hT2]
    calc _ ≤ 2 * A * η / m := b1
      _ = 2 * A * η / m ^ 2 * m := by field_simp
      _ ≤ 2 * A * η / m ^ 2 * T₂ y₀ := mul_le_mul_of_nonneg_left hT2q (by positivity)
  -- slopes of f and g, values at the edge
  have fS : ∀ y : ℝ × ℝ, S₁ y - κ * S₂ y = (a₁ + l₁ 0 * (L / 2) - κ * (a₂ + l₂ 0 * (L / 2))) +
      (l₁ 1 - κ * l₂ 1) * y.1 + (l₁ 2 - κ * l₂ 2) * y.2 := fun y => by
    simp only [S₁, S₂, affineFn_xN]; ring
  have gT : ∀ w : ℝ × ℝ, T₁ w - T₂ w / κ = (a₁ + l₁ 1 * (L / 2) - (a₂ + l₂ 1 * (L / 2)) / κ) +
      (l₁ 0 - l₂ 0 / κ) * w.1 + (l₁ 2 - l₂ 2 / κ) * w.2 := fun w => by
    simp only [T₁, T₂, affineFn_facePt]; ring
  have f0 := hf y₀ (by rw [d0]; exact z8)
  have f1 := hf y₁ (by rw [d1]; exact lt8)
  have f2 := hf y₂ (by rw [d2]; exact lt8)
  have g0 := hg y₀ (by rw [d0]; exact z8)
  have g1 := hg y₁ (by rw [d1]; exact lt8)
  have g2 := hg y₂ (by rw [d2]; exact lt8)
  rw [fS] at f0 f1 f2
  rw [gT] at g0 g1 g2
  simp only [y₀, y₁, y₂] at f0 f1 f2 g0 g1 g2
  set F1 := l₁ 1 - κ * l₂ 1
  set F2 := l₁ 2 - κ * l₂ 2
  set G1 := l₁ 0 - l₂ 0 / κ
  set G2 := l₁ 2 - l₂ 2 / κ
  have sl : ∀ {u v B c : ℝ}, |u| ≤ B → |u + c * r| ≤ B → |c| ≤ 2 * B / r := by
    intro u v B c h1 h2
    rw [le_div_iff₀ hr0]
    have : c * r = (u + c * r) - u := by ring
    calc |c| * r = |c * r| := by rw [abs_mul, abs_of_pos hr0]
      _ = |(u + c * r) - u| := by rw [← this]
      _ ≤ 2 * B := (abs_sub _ _).trans (by linarith)
  have hF1 : |F1| ≤ 2 * (η / m) / r := sl (v := 0) f0 (by convert f1 using 2; ring)
  have hF2 : |F2| ≤ 2 * (η / m) / r := sl (v := 0) f0 (by convert f2 using 2; ring)
  have hG1 : |G1| ≤ 2 * (2 * A * η / m ^ 2) / r := sl (v := 0) g0 (by convert g1 using 2; ring)
  have hG2 : |G2| ≤ 2 * (2 * A * η / m ^ 2) / r := sl (v := 0) g0 (by convert g2 using 2; ring)
  have hr' : r = ρ / 16 := hr
  -- values at the edge point
  have fe : |S₁ e - κ * S₂ e| ≤ 9 * η / m := by
    rw [fS]
    have : (a₁ + l₁ 0 * (L / 2) - κ * (a₂ + l₂ 0 * (L / 2))) + F1 * e.1 + F2 * e.2 =
        ((a₁ + l₁ 0 * (L / 2) - κ * (a₂ + l₂ 0 * (L / 2))) + F1 * (L / 2 - ρ / 4) + F2 * z) +
          F1 * (4 * r) := by simp only [e]; rw [hr']; ring
    rw [this]
    have h4 : |F1 * (4 * r)| ≤ 8 * (η / m) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * r)]
      calc |F1| * (4 * r) ≤ 2 * (η / m) / r * (4 * r) := by gcongr
        _ = 8 * (η / m) := by field_simp; ring
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ η / m + 8 * (η / m) := add_le_add f0 h4
      _ = 9 * η / m := by ring
  have ge : |T₁ e - T₂ e / κ| ≤ 18 * A * η / m ^ 2 := by
    rw [gT]
    have : (a₁ + l₁ 1 * (L / 2) - (a₂ + l₂ 1 * (L / 2)) / κ) + G1 * e.1 + G2 * e.2 =
        ((a₁ + l₁ 1 * (L / 2) - (a₂ + l₂ 1 * (L / 2)) / κ) + G1 * (L / 2 - ρ / 4) + G2 * z) +
          G1 * (4 * r) := by simp only [e]; rw [hr']; ring
    rw [this]
    have h4 : |G1 * (4 * r)| ≤ 8 * (2 * A * η / m ^ 2) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * r)]
      calc |G1| * (4 * r) ≤ 2 * (2 * A * η / m ^ 2) / r * (4 * r) := by gcongr
        _ = 8 * (2 * A * η / m ^ 2) := by field_simp; ring
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ 2 * A * η / m ^ 2 + 8 * (2 * A * η / m ^ 2) := add_le_add g0 h4
      _ = 18 * A * η / m ^ 2 := by ring
  -- the ratio is close to one
  set D₀ := (9 / m + 18 * A / m ^ 2) / m with hD₀
  have hT2e : m ≤ T₂ e := by rw [← eS₂]; exact hS2e
  have hk : |κ - 1 / κ| ≤ D₀ * η := by
    have e1 : (S₁ e - κ * S₂ e) - (T₁ e - T₂ e / κ) = T₂ e * (1 / κ - κ) := by
      rw [eS₁, eS₂]; field_simp; ring
    have h1 : |T₂ e * (1 / κ - κ)| ≤ 9 * η / m + 18 * A * η / m ^ 2 := by
      rw [← e1]; exact (abs_sub _ _).trans (add_le_add fe ge)
    rw [abs_mul, abs_of_pos (hm.trans_le hT2e), abs_sub_comm] at h1
    have h2 : m * |κ - 1 / κ| ≤ 9 * η / m + 18 * A * η / m ^ 2 :=
      (mul_le_mul_of_nonneg_right hT2e (abs_nonneg _)).trans h1
    rw [hD₀, div_mul_eq_mul_div, le_div_iff₀ hm]
    have : (9 / m + 18 * A / m ^ 2) * η = 9 * η / m + 18 * A * η / m ^ 2 := by ring
    linarith
  have hk1 : |κ - 1| ≤ D₀ * η := by
    refine le_trans ?_ hk
    have e1 : κ - 1 / κ = (κ - 1) * ((κ + 1) / κ) := by field_simp; ring
    rw [e1, abs_mul, abs_of_pos (by positivity : 0 < (κ + 1) / κ)]
    have : 1 ≤ (κ + 1) / κ := by rw [le_div_iff₀ hκ0]; linarith
    nlinarith [abs_nonneg (κ - 1)]
  have hk2 : |1 / κ - 1| ≤ A / m * (D₀ * η) := by
    have e1 : 1 / κ - 1 = -(κ - 1) / κ := by field_simp; ring
    rw [e1, abs_div, abs_neg, abs_of_pos hκ0, div_le_iff₀ hκ0]
    have hmA : 0 < m / A := div_pos hm hA0
    calc |κ - 1| ≤ D₀ * η := hk1
      _ = A / m * (D₀ * η) * (m / A) := by field_simp
      _ ≤ A / m * (D₀ * η) * κ := by
          apply mul_le_mul_of_nonneg_left hκlo; positivity
  -- the coefficient differences
  have hD0 : 0 ≤ D₀ := by positivity
  have sr : 2 * (η / m) / r = 32 / (m * ρ) * η := by rw [hr']; field_simp; ring
  have sr' : 2 * (2 * A * η / m ^ 2) / r = 64 * A / (m ^ 2 * ρ) * η := by rw [hr']; field_simp; ring
  have Al : ∀ j, |l₂ j * (κ - 1)| ≤ A * (D₀ * η) := fun j => by
    rw [abs_mul]; exact mul_le_mul (hl₂ j) hk1 (abs_nonneg _) (hA0.le)
  have Al' : ∀ j, |l₂ j * (1 / κ - 1)| ≤ A * (A / m * (D₀ * η)) := fun j => by
    rw [abs_mul]; exact mul_le_mul (hl₂ j) hk2 (abs_nonneg _) (hA0.le)
  have hS : s5SlopeConst ρ m A * η = 32 / (m * ρ) * η + 64 * A / (m ^ 2 * ρ) * η +
      A * (D₀ * η) + A * (A / m * (D₀ * η)) := by unfold s5SlopeConst; rw [hD₀]; ring
  have hpos1 : 0 ≤ 64 * A / (m ^ 2 * ρ) * η := by positivity
  have hpos2 : 0 ≤ 32 / (m * ρ) * η := by positivity
  have hpos3 : 0 ≤ A * (A / m * (D₀ * η)) := by positivity
  have hpos4 : 0 ≤ A * (D₀ * η) := by positivity
  have l1b : |l₁ 1 - l₂ 1| ≤ s5SlopeConst ρ m A * η := by
    have : l₁ 1 - l₂ 1 = F1 + l₂ 1 * (κ - 1) := by simp only [F1]; ring
    rw [this, hS]; refine (abs_add_le _ _).trans ?_; rw [← sr] at hpos2 ⊢; linarith [Al 1]
  have l2b : |l₁ 2 - l₂ 2| ≤ s5SlopeConst ρ m A * η := by
    have : l₁ 2 - l₂ 2 = F2 + l₂ 2 * (κ - 1) := by simp only [F2]; ring
    rw [this, hS]; refine (abs_add_le _ _).trans ?_; rw [← sr] at hpos2 ⊢; linarith [Al 2]
  have l0b : |l₁ 0 - l₂ 0| ≤ s5SlopeConst ρ m A * η := by
    have : l₁ 0 - l₂ 0 = G1 + l₂ 0 * (1 / κ - 1) := by simp only [G1]; field_simp; ring
    rw [this, hS]; refine (abs_add_le _ _).trans ?_; rw [← sr'] at hpos1 ⊢; linarith [Al' 0]
  have hl : ∀ j, |l₁ j - l₂ j| ≤ s5SlopeConst ρ m A * η := fun j => by
    fin_cases j
    · exact l0b
    · exact l1b
    · exact l2b
  refine ⟨?_, hl⟩
  -- the constant term, from the value at the edge point
  have he : |S₁ e - S₂ e| ≤ 9 * η / m + A * (D₀ * η) := by
    have : S₁ e - S₂ e = (S₁ e - κ * S₂ e) + S₂ e * (κ - 1) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add fe ?_)
    rw [abs_mul, abs_of_pos (hm.trans_le hS2e)]
    exact mul_le_mul hS2e' hk1 (abs_nonneg _) hA0.le
  have ea : a₁ - a₂ = (S₁ e - S₂ e) - (l₁ 0 - l₂ 0) * (L / 2) - (l₁ 1 - l₂ 1) * (L / 2) -
      (l₁ 2 - l₂ 2) * z := by simp only [S₁, S₂, affineFn_xN, e]; ring
  have hL : 0 ≤ L / 2 := (abs_nonneg z).trans hzL
  have hKs : 0 ≤ s5SlopeConst ρ m A * η := (abs_nonneg _).trans (hl 0)
  have b0 : |(l₁ 0 - l₂ 0) * (L / 2)| ≤ L / 2 * (s5SlopeConst ρ m A * η) := by
    rw [abs_mul, abs_of_nonneg hL, mul_comm]; exact mul_le_mul_of_nonneg_left l0b hL
  have b1 : |(l₁ 1 - l₂ 1) * (L / 2)| ≤ L / 2 * (s5SlopeConst ρ m A * η) := by
    rw [abs_mul, abs_of_nonneg hL, mul_comm]; exact mul_le_mul_of_nonneg_left l1b hL
  have b2 : |(l₁ 2 - l₂ 2) * z| ≤ L / 2 * (s5SlopeConst ρ m A * η) := by
    rw [abs_mul, mul_comm]; exact mul_le_mul hzL l2b (abs_nonneg _) hL
  rw [ea]
  have hC : s5Const L ρ m A * η = 9 * η / m + A * (D₀ * η) +
      3 * (L / 2) * (s5SlopeConst ρ m A * η) := by unfold s5Const; rw [hD₀]; ring
  rw [hC]
  have t1 := abs_sub (S₁ e - S₂ e - (l₁ 0 - l₂ 0) * (L / 2) - (l₁ 1 - l₂ 1) * (L / 2))
    ((l₁ 2 - l₂ 2) * z)
  have t2 := abs_sub (S₁ e - S₂ e - (l₁ 0 - l₂ 0) * (L / 2)) ((l₁ 1 - l₂ 1) * (L / 2))
  have t3 := abs_sub (S₁ e - S₂ e) ((l₁ 0 - l₂ 0) * (L / 2))
  linarith

end Elementary

/-! ## Step A, uniform over the class and with noisy data -/

section StepA

variable {L z ρ : ℝ}

/-- `exists_pairing_edge_formula` with the constant chosen before the conductivity: it depends
only on `L, z, ρ, σ, m, A, c, C`. -/
theorem exists_pairing_edge_formula_unif (hL : 0 < L) (hρ : 0 < ρ) (hρz : 9 * ρ ≤ L / 2 - |z|)
    {σ m A c C : ℝ} (hσ0 : 0 < σ) (hσL : σ < L / 2) (hm : 0 < m) (hc : 0 < c)
    (_hmA : m ≤ A) (hcC : c ≤ C) :
    ∃ K, ∀ {γ s : R3 → ℝ} {a : ℝ} {l : Fin 3 → ℝ} (hγ : Continuous γ)
      (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C) (hs : AffineLayer L σ m A γ s a l),
      ∀ θ₁ θ₂ η₁ η₂ : ℝ → ℝ, ∀ (hθ : IsPatchTest L z ρ θ₁ θ₂)
      (hη : IsPatchTest L z ρ η₁ η₂),
      |weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
          (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
            (contDiff_one_of_top (contDiff_sepIn L σ hη)))
          (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
            (contDiff_one_of_top (contDiff_sepOut L σ hθ))) -
        edgeIntegral L (refSqrt m A hm (le_of_layer hs) a l) θ₁ θ₂ η₁ η₂| ≤
        K * (((∫ t, |θ₁ t|) * ∫ t, |θ₂ t|) * ((∫ t, |η₁ t|) * ∫ t, |η₂ t|)) := by
  have hm2 : 0 < m / 2 := half_pos hm
  set c' := min c ((m / 2) ^ 2) with hc'_def
  set C' := max C ((A + m) ^ 2) with hC'_def
  have hc' : 0 < c' := lt_min hc (by positivity)
  have hcC' : c' ≤ C' := (min_le_left _ _).trans (hcC.trans (le_max_left _ _))
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_laplace_edge_formula (z := z) hL hρ hρz
  refine ⟨(C' - c') * faceK L σ (A + m) c' ^ 2 + K₀ * (A + m / 2) ^ 2,
    fun {γ s a l} hγ hb hs θ₁ θ₂ η₁ η₂ hθ hη => ?_⟩
  set σ₀ := refSqrt m A hm (le_of_layer hs) a l with hσ₀
  have hσ₀s : ContDiff ℝ ∞ σ₀ := contDiff_refSqrt m A hm _ a l
  have hmA := le_of_layer hs
  have hs' : AffineLayer L σ (m / 2) (A + m) γ s a l :=
    affineLayer_mono hs le_rfl (by linarith) (by linarith)
  have hs0 := refSqrt_layer hL hs hσL.le hm
  have hs0' : AffineLayer L σ (m / 2) (A + m) (fun x => σ₀ x ^ 2) σ₀ a l :=
    affineLayer_mono hs0 hσ0.le le_rfl le_rfl
  have hb' : ∀ x, c' ≤ γ x ∧ γ x ≤ C' := fun x =>
    ⟨(min_le_left _ _).trans (hb x).1, (hb x).2.trans (le_max_left _ _)⟩
  have hγ0 : Continuous fun x => σ₀ x ^ 2 := hσ₀s.continuous.pow 2
  have hσb := refSqrt_bnd m A hm hmA a l
  have hb0 : ∀ x, c' ≤ σ₀ x ^ 2 ∧ σ₀ x ^ 2 ≤ C' := fun x => by
    obtain ⟨h1, h2⟩ := hσb x
    refine ⟨(min_le_right _ _).trans (pow_le_pow_left₀ hm2.le h1 2),
      le_trans ?_ (le_max_right _ _)⟩
    exact pow_le_pow_left₀ (hm2.le.trans h1) (h2.trans (by linarith)) 2
  have hcC : c' ≤ C' := hcC'
  set B := A + m / 2
  have hB : ∀ x, |σ₀ x| ≤ B := fun x => by
    rw [abs_of_pos (hm2.trans_le (hσb x).1)]; exact (hσb x).2
  set Nθ := (∫ t, |θ₁ t|) * ∫ t, |θ₂ t|
  set Nη := (∫ t, |η₁ t|) * ∫ t, |η₂ t|
  have hNθ : 0 ≤ Nθ := mul_nonneg (integral_nonneg fun _ => abs_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _)
  have hNη : 0 ≤ Nη := mul_nonneg (integral_nonneg fun _ => abs_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _)
  have hz1 := le_abs_self z
  have hz2 := neg_abs_le z
  -- the remainder (piece P4)
  have hrem := abs_remainder_le_L1_faces hL hc' hm2 hγ hγ0 hb' hb0 hs' hs0' (R₀ := σ) le_rfl
    (by linarith) hσL 1 0 (a₁ := L / 2 - 2 * ρ) (b₁ := L / 2) (a₂ := z - 2 * ρ) (b₂ := z + 2 * ρ)
    (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
    ((contDiff_chiN L σ).of_le (by simp)) (hη.smooth₁.of_le (by simp)) (hη.smooth₂.of_le (by simp))
    (fun t ht => chiN_zero hσL ht) (chiN_half hσL)
    (fun t ht => eq_zero_of_notMem_win hη.supp₁ fun hm' => by
      simp only [win1, mem_Ioo] at hm'; rcases ht with ht | ht <;> linarith)
    (fun t ht => eq_zero_of_notMem_win hη.supp₂ fun hm' => by
      simp only [win2, mem_Ioo] at hm'; rcases ht with ht | ht <;> linarith)
    (a₁' := L / 2 - 2 * ρ) (b₁' := L / 2) (a₂' := z - 2 * ρ) (b₂' := z + 2 * ρ)
    (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
    ((contDiff_chiN L σ).of_le (by simp)) (hθ.smooth₁.of_le (by simp)) (hθ.smooth₂.of_le (by simp))
    (fun t ht => chiN_zero hσL ht) (chiN_half hσL)
    (fun t ht => eq_zero_of_notMem_win hθ.supp₁ fun hm' => by
      simp only [win1, mem_Ioo] at hm'; rcases ht with ht | ht <;> linarith)
    (fun t ht => eq_zero_of_notMem_win hθ.supp₂ fun hm' => by
      simp only [win2, mem_Ioo] at hm'; rcases ht with ht | ht <;> linarith)
  -- the reference gauge (piece P5)
  have hDN : Disjoint {x : R3 | x 0 < x 1} {x : R3 | x 1 < x 0} :=
    Set.disjoint_left.2 fun x h1 h2 => by simp only [mem_ofPred_eq] at h1 h2; linarith
  have hgauge := pairing_eq_reference_gauge_embH1 hL hc' hm2 hγ0 hb0 hs0 hDN
    (contDiff_sepIn L σ hη) (contDiff_sepOut L σ hθ)
    (vanishesOffPatch_in hL hσL hσ0 hη hρz hρ) (vanishesOffPatch_out hL hσL hσ0 hθ hρz hρ)
  -- the traces: edge data
  have hf1 : ContDiff ℝ ∞ fun w => σ₀ (facePt (L / 2) w) := hσ₀s.comp (contDiff_facePt _)
  have hf2 : ContDiff ℝ ∞ fun u => σ₀ (xN L u) :=
    hσ₀s.comp ((swap01 : R3 ≃ₗᵢ[ℝ] R3).toContinuousLinearEquiv.contDiff.comp (contDiff_facePt _))
  have hgi := hη.contDiff hf1
  have hho := hθ.contDiff hf2
  have hu2 : ContDiff ℝ 2 fun x => σ₀ x * (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm) x :=
    (hσ₀s.mul (contDiff_sepIn L σ hη)).of_le (by simp)
  have hv2 : ContDiff ℝ 2 fun x => σ₀ x * (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm) x :=
    (hσ₀s.mul (contDiff_sepOut L σ hθ)).of_le (by simp)
  have he2 : ContDiff ℝ 2 (edgeDatum (L / 2) (gIn L σ₀ η₁ η₂) (bumpB L z ρ hρ)) :=
    (contDiff_edgeDatum hgi (bumpB L z ρ hρ).contDiff).of_le (by simp)
  have he2' : ContDiff ℝ 2 (edgeDatum (L / 2) (hOut L σ₀ θ₁ θ₂) (bumpS L z ρ hρ) ∘ swap01) :=
    contDiff_comp_faceIso 1 true ((contDiff_edgeDatum hho (bumpS L z ρ hρ).contDiff).of_le
      (by simp))
  have htr := weakAnisoDtNPairing_congr_bdry hL one_pos (continuous_isoMat3 continuous_const)
    (isAnisoElliptic_isoMat3 one_bounds) hu2 he2 hv2 he2'
    (trace_in hL hρ hρz (by linarith) hσL σ₀ hη) (trace_out hL hρ hρz (by linarith) hσL σ₀ hθ)
  have hlap := hK₀ (gIn L σ₀ η₁ η₂) (hOut L σ₀ θ₁ θ₂) hgi hho (hη.hasCompactSupport _)
    (hθ.hasCompactSupport _) (hη.tsupport_subset _) (hθ.tsupport_subset _) (hη.lt _) (hθ.lt _)
  have hLg := hη.integral_abs_prodFn_le hf1 (fun w => hB _)
  have hLh := hθ.integral_abs_prodFn_le hf2 (fun w => hB _)
  -- assemble
  have e1 : weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
      (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
        (contDiff_one_of_top (contDiff_sepIn L σ hη)))
      (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
        (contDiff_one_of_top (contDiff_sepOut L σ hθ))) =
      weakAnisoDtNPairing hL hc' (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb')
      (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
        (contDiff_one_of_top (contDiff_sepIn L σ hη)))
      (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
        (contDiff_one_of_top (contDiff_sepOut L σ hθ))) :=
    weakAnisoDtNPairing_bounds_indep hL hc hc' _ _ _ _ _
  have e2 : weakAnisoDtNPairing hL hc' (continuous_isoMat3 hγ0) (isAnisoElliptic_isoMat3 hb0)
      (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
        (contDiff_one_of_top (contDiff_sepIn L σ hη)))
      (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
        (contDiff_one_of_top (contDiff_sepOut L σ hθ))) =
      D1 hL (embH1 L hL (edgeDatum (L / 2) (gIn L σ₀ η₁ η₂) (bumpB L z ρ hρ))
            ((contDiff_edgeDatum hgi (bumpB L z ρ hρ).contDiff).of_le (by simp)))
          (embH1 L hL (edgeDatum (L / 2) (hOut L σ₀ θ₁ θ₂) (bumpS L z ρ hρ) ∘ swap01)
            (contDiff_comp_faceIso 1 true
              ((contDiff_edgeDatum hho (bumpS L z ρ hρ).contDiff).of_le (by simp)))) := by
    rw [hgauge]
    exact htr
  have hrem' := hrem
  rw [← e1] at hrem'
  rw [e2] at hrem'
  have hfL : (C' - c') * ((faceK L σ (A + m) c' * faceL1 L θ₁ θ₂) *
      (faceK L σ (A + m) c' * faceL1 L η₁ η₂)) ≤
        (C' - c') * faceK L σ (A + m) c' ^ 2 * (Nθ * Nη) := by
    have h1 := hθ.faceL1_le
    have h2 := hη.faceL1_le
    have h3 := faceL1_nonneg L θ₁ θ₂
    have h4 := faceL1_nonneg L η₁ η₂
    have hCc : 0 ≤ C' - c' := by linarith
    have : faceL1 L θ₁ θ₂ * faceL1 L η₁ η₂ ≤ Nθ * Nη := mul_le_mul h1 h2 h4 hNθ
    calc _ = (C' - c') * faceK L σ (A + m) c' ^ 2 * (faceL1 L θ₁ θ₂ * faceL1 L η₁ η₂) := by ring
      _ ≤ _ := by gcongr
  have hlap' : K₀ * (∫ w, |gIn L σ₀ η₁ η₂ w|) * (∫ w, |hOut L σ₀ θ₁ θ₂ w|) ≤
      K₀ * B ^ 2 * (Nθ * Nη) := by
    have hg0 : 0 ≤ ∫ w, |gIn L σ₀ η₁ η₂ w| := integral_nonneg fun _ => abs_nonneg _
    calc K₀ * (∫ w, |gIn L σ₀ η₁ η₂ w|) * (∫ w, |hOut L σ₀ θ₁ θ₂ w|) ≤
        K₀ * (B * Nη) * (B * Nθ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLg hK₀0) hLh
            (integral_nonneg fun _ => abs_nonneg _) (mul_nonneg hK₀0 (hg0.trans hLg))
      _ = _ := by ring
  have hT : edgeIntegral L σ₀ θ₁ θ₂ η₁ η₂ = ∫ y in boxCube 2 L, hOut L σ₀ θ₁ θ₂ (y 0, y 1) *
      (∫ w, gIn L σ₀ η₁ η₂ w * kerN (L / 2) (L / 2) 0 (boxPoint b3 0 (L / 2) y) w) /
        (2 * Real.pi) := rfl
  rw [hT]
  exact (abs_sub_le _ _ _).trans ((add_le_add (hrem'.trans hfL) (hlap.trans hlap')).trans_eq
    (by ring))


/-- **Step A, two conductivities, noisy data, uniform constant.** If the patch data of `γ₁, γ₂`
agree up to `ε`, the step-B integral of `edgeF` is bounded by `K` times the four `L¹` norms plus the
noise `ε ‖G‖ ‖H‖` of the two tests; `K` depends only on the class and the geometry. -/
theorem exists_edgeF_product_bound_noisy (hL : 0 < L) (hρ : 0 < ρ) (hρz : 9 * ρ ≤ L / 2 - |z|)
    {σ m A c C r : ℝ} (hσ0 : 0 < σ) (hσL : σ < L / 2) (hm : 0 < m) (hc : 0 < c) (hmA : m ≤ A)
    (hcC : c ≤ C) (hr : 5 * ρ ≤ r) {V_D V_N : Set R3}
    (hD : ∀ x, IsBoxBdryPoint L x → x 1 = L / 2 → x 0 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_D)
    (hN : ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → x 1 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_N) :
    ∃ K, ∀ {γ₁ γ₂ s₁ s₂ : R3 → ℝ} {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
      (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
      (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
      (_hs₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁) (_hs₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂) {ε : ℝ},
      LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N ε →
      ∀ θ₁ θ₂ η₁ η₂ : ℝ → ℝ, ∀ (hθ : IsPatchTest L z ρ θ₁ θ₂) (hη : IsPatchTest L z ρ η₁ η₂),
        |∫ q, prodTest θ₁ θ₂ η₁ η₂ q * edgeF L a₁ a₂ l₁ l₂ q.1 q.2| ≤
          K * (((∫ t, |θ₁ t|) * ∫ t, |θ₂ t|) * ((∫ t, |η₁ t|) * ∫ t, |η₂ t|)) +
          ε * boxNorm L (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
              (contDiff_one_of_top (contDiff_sepIn L σ hη))) *
            boxNorm L (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
              (contDiff_one_of_top (contDiff_sepOut L σ hθ))) := by
  obtain ⟨K₁, hK₁⟩ := exists_pairing_edge_formula_unif (z := z) hL hρ hρz hσ0 hσL hm hc hmA hcC
  refine ⟨K₁ + K₁, fun {γ₁ γ₂ s₁ s₂ a₁ a₂ l₁ l₂} hγ₁ hγ₂ hb₁ hb₂ hs₁ hs₂ {ε} hdata θ₁ θ₂ η₁ η₂ hθ
    hη => ?_⟩
  have e1 := hK₁ hγ₁ hb₁ hs₁ θ₁ θ₂ η₁ η₂ hθ hη
  have e2 := hK₁ hγ₂ hb₂ hs₂ θ₁ θ₂ η₁ η₂ hθ hη
  have hd := hdata _ _ (contDiff_sepIn L σ hη) (contDiff_sepOut L σ hθ)
    (vanishesOffPatch_in_of hL hσL hσ0 hη hρz hρ hr hD)
    (vanishesOffPatch_out_of hL hσL hσ0 hθ hρz hρ hr hN)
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
  set W := ε * boxNorm L (embH1 L hL (sepTest (chiN L σ) η₁ η₂ ∘ (faceIso 1 true).symm)
      (contDiff_one_of_top (contDiff_sepIn L σ hη))) *
    boxNorm L (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
      (contDiff_one_of_top (contDiff_sepOut L σ hθ)))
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

/-! ## Bump tests and their `H¹` norms -/

section Tests

theorem tsupport_bumpTest_subset {r : ℝ} (hr : 0 < r) (y : ℝ) :
    tsupport (bumpTest r y) ⊆ Icc (y - r) (y + r) := by
  refine closure_minimal (fun t ht => ?_) isClosed_Icc
  by_contra hn
  have h : r ≤ |t - y| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact ht (TinyDisjointPatchLogStability3D.bumpTest_eq_zero hr h)

theorem integral_abs_bumpTest {r : ℝ} (hr : 0 < r) (y : ℝ) : ∫ t, |bumpTest r y t| = 1 := by
  simp_rw [abs_of_nonneg (bumpTest_nonneg hr y _)]
  exact integral_bumpTest hr y

/-- Two bumps of width `r` whose closed supports sit inside the windows form a patch test. -/
theorem isPatchTest_bump {L z ρ r c₁ c₂ : ℝ} (hr : 0 < r) (h1 : L / 2 - 2 * ρ < c₁ - r)
    (h2 : c₁ + r < L / 2) (h3 : z - 2 * ρ < c₂ - r) (h4 : c₂ + r < z + 2 * ρ) :
    IsPatchTest L z ρ (bumpTest r c₁) (bumpTest r c₂) :=
  ⟨contDiff_bumpTest r c₁, contDiff_bumpTest r c₂,
    (tsupport_bumpTest_subset hr c₁).trans fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    (tsupport_bumpTest_subset hr c₂).trans fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

theorem abs_chiN_le (L σ t : ℝ) : |chiN L σ t| ≤ 1 := by
  unfold chiN
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem abs_deriv_chiN_le {L σ : ℝ} (hσL : σ < L / 2) (t : ℝ) :
    |deriv (chiN L σ) t| ≤ stepSlope / (L / 2 - (σ + L / 2) / 2) := by
  set d := L / 2 - (σ + L / 2) / 2 with hd_def
  have hd : 0 < d := by rw [hd_def]; linarith
  have hfun : chiN L σ = fun t => Real.smoothTransition ((t - (σ + L / 2) / 2) / d) := rfl
  have h1 : HasDerivAt (fun t : ℝ => (t - (σ + L / 2) / 2) / d) (1 / d) t :=
    ((hasDerivAt_id t).sub_const _).div_const d
  have h2 : HasDerivAt (fun t => Real.smoothTransition ((t - (σ + L / 2) / 2) / d))
      (deriv Real.smoothTransition ((t - (σ + L / 2) / 2) / d) * (1 / d)) t :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) _).hasDerivAt.comp t h1
  rw [hfun, h2.deriv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / d)]
  calc _ ≤ stepSlope * (1 / d) :=
        mul_le_mul_of_nonneg_right (abs_deriv_smoothTransition_le _) (by positivity)
    _ = _ := by ring

/-- **Norm of the bump tests.** `‖χ(x_n) η_{r,c₁} η_{r,c₂}‖_{H¹(Q_L)} ≤ C_b r⁻³` for `r ≤ 1`, on any
face (the pullback by `faceIso j true` is an isometry). -/
theorem exists_boxNorm_sepTest_bump_le {L σ : ℝ} (hL : 0 < L) (hσL : σ < L / 2) :
    ∃ Cb, 0 ≤ Cb ∧ ∀ (j : Fin 3) {r : ℝ}, 0 < r → r ≤ 1 → ∀ (c₁ c₂ : ℝ)
      (h : ContDiff ℝ 1 (sepTest (chiN L σ) (bumpTest r c₁) (bumpTest r c₂) ∘ (faceIso j
          true).symm)),
      boxNorm L (embH1 L hL _ h) ≤ Cb * r⁻¹ ^ 3 := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_deriv_unitBump
  set Mχ := max 1 (stepSlope / (L / 2 - (σ + L / 2) / 2)) with hMχ
  have hM1 : 1 ≤ Mχ := le_max_left _ _
  set C₀ := L ^ 3 * (Mχ ^ 2 * (1 + 3 * (1 + K) ^ 2)) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  refine ⟨Real.sqrt C₀, Real.sqrt_nonneg _, fun j r hr hr1 c₁ c₂ h => ?_⟩
  have hφ : ContDiff ℝ 1 (sepTest (chiN L σ) (bumpTest r c₁) (bumpTest r c₂)) :=
    contDiff_sepTest ((contDiff_chiN L σ).of_le (by simp)) ((contDiff_bumpTest r c₁).of_le (by
        simp))
      ((contDiff_bumpTest r c₂).of_le (by simp))
  have hsq := norm_embH1_bumpTest_sq_le hL ((contDiff_chiN L σ).of_le (by simp)) (Mχ := Mχ)
    (fun t => (abs_chiN_le L σ t).trans hM1) (fun t => (abs_deriv_chiN_le hσL t).trans
      (le_max_right _ _)) hK hr c₁ c₂ hφ
  rw [AnyFaceTinyPatchLogStability3D.boxNorm_eq_norm, ← norm_pullbackH1Face hL j true,
      pullbackH1Face_embH1_symm hL j true hφ]
  set x := r⁻¹ with hx
  have hx1 : 1 ≤ x := by rw [hx]; exact one_le_inv₀ hr |>.2 hr1
  have hx0 : 0 ≤ x := by linarith
  have hKr : K / r ^ 2 = K * x ^ 2 := by rw [hx, inv_pow, div_eq_mul_inv]
  rw [hKr] at hsq
  have hb : L ^ 3 * ((Mχ * (x * x)) ^ 2 + 3 * (Mχ * (x * (x + K * x ^ 2))) ^ 2) ≤ C₀ * (x ^ 3) ^ 2
      := by
    have e1 : Mχ * (x * x) ≤ Mχ * x ^ 3 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); nlinarith
    have e2 : Mχ * (x * (x + K * x ^ 2)) ≤ Mχ * ((1 + K) * x ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); nlinarith
    have f1 : (Mχ * (x * x)) ^ 2 ≤ (Mχ * x ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) e1 2
    have f2 : (Mχ * (x * (x + K * x ^ 2))) ^ 2 ≤ (Mχ * ((1 + K) * x ^ 3)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) e2 2
    rw [hC₀]
    have hL3 : 0 ≤ L ^ 3 := by positivity
    calc _ ≤ L ^ 3 * ((Mχ * x ^ 3) ^ 2 + 3 * (Mχ * ((1 + K) * x ^ 3)) ^ 2) := by gcongr
      _ = _ := by ring
  have := hsq.trans hb
  calc ‖embH1 L hL (sepTest (chiN L σ) (bumpTest r c₁) (bumpTest r c₂)) hφ‖
      = Real.sqrt (‖embH1 L hL (sepTest (chiN L σ) (bumpTest r c₁) (bumpTest r c₂)) hφ‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (C₀ * (x ^ 3) ^ 2) := Real.sqrt_le_sqrt this
    _ = Real.sqrt C₀ * x ^ 3 := by
        rw [Real.sqrt_mul hC₀0, Real.sqrt_sq (by positivity)]

end Tests

/-! ## Scaled approximate identity near the edge and the Hölder bound (steps B, C, S5) -/

section Scaled

/-- The kernel in scaled edge coordinates. -/
def kerScaled (L z : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  kerN (L / 2) (L / 2) 0 (xN L ((L / 2, z) + q.1)) ((L / 2, z) + q.2)

theorem contDiffAt_kerScaled (L z : ℝ) {q : (ℝ × ℝ) × (ℝ × ℝ)} (hq : q.2.1 < 0) :
    ContDiffAt ℝ 1 (kerScaled L z) q := by
  have hF : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      xN L ((L / 2, z) + q.1) - facePt (L / 2 + 0) ((L / 2, z) + q.2)) := by
    unfold xN
    have h1 : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × (ℝ × ℝ) => facePt (L / 2) ((L / 2, z) + q.1)) :=
      (contDiff_facePt (L / 2)).comp (contDiff_const.add contDiff_fst)
    have h2 : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × (ℝ × ℝ) => facePt (L / 2 + 0) ((L / 2, z) + q.2)) :=
      (contDiff_facePt (L / 2 + 0)).comp (contDiff_const.add contDiff_snd)
    exact ((swap01 : R3 ≃ₗᵢ[ℝ] R3).contDiff.comp h1).sub h2
  have hne : xN L ((L / 2, z) + q.1) - facePt (L / 2 + 0) ((L / 2, z) + q.2) ≠ 0 := by
    intro h0
    have := congrArg (fun v : R3 => v 0) h0
    simp at this
    linarith
  have hD : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      ‖xN L ((L / 2, z) + q.1) - facePt (L / 2 + 0) ((L / 2, z) + q.2)‖ ^ 5) q :=
    ((contDiffAt_norm (𝕜 := ℝ) hne).comp q hF.contDiffAt).pow 5
  have hNum : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      6 * (L / 2 + 0 - xN L ((L / 2, z) + q.1) 1) * (((L / 2, z) + q.2).1 - L / 2)) := by
    have : (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        6 * (L / 2 + 0 - xN L ((L / 2, z) + q.1) 1) * (((L / 2, z) + q.2).1 - L / 2)) =
        fun q => 6 * (-q.1.1) * q.2.1 := by
      funext q; simp
    rw [this]; fun_prop
  have hden : ‖xN L ((L / 2, z) + q.1) - facePt (L / 2 + 0) ((L / 2, z) + q.2)‖ ^ 5 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.2 hne)
  exact hNum.contDiffAt.div hD hden


/-- The centre `((-ρ/4, 0), (-ρ/4, 0))` of the scaled base set. -/
def baseCentre (ρ : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) := ((-(ρ / 4), 0), (-(ρ / 4), 0))

theorem coords_of_mem_closedBall {ρ s : ℝ} {q : (ℝ × ℝ) × (ℝ × ℝ)} (hq : q ∈ closedBall (baseCentre
    ρ) s) :
    |q.1.1 + ρ / 4| ≤ s ∧ |q.1.2| ≤ s ∧ |q.2.1 + ρ / 4| ≤ s ∧ |q.2.2| ≤ s := by
  rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff,
    max_le_iff] at hq
  simp only [baseCentre, Real.dist_eq, sub_neg_eq_add, sub_zero] at hq
  exact ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2⟩

theorem kerScaled_ne_zero (L z : ℝ) {q : (ℝ × ℝ) × (ℝ × ℝ)} (h1 : q.1.1 < 0) (h2 : q.2.1 < 0) :
    kerScaled L z q ≠ 0 := by
  unfold kerScaled
  refine kerN_ne_zero (by simp) ?_ ?_
  · simp; linarith
  · simp; linarith

theorem exists_kerScaled_bounds (L z : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Lk kmax kmin : ℝ, 0 ≤ Lk ∧ 0 ≤ kmax ∧ 0 < kmin ∧
      (∀ q ∈ closedBall (baseCentre ρ) (3 * ρ / 16), ∀ q' ∈ closedBall (baseCentre ρ) (3 * ρ / 16),
        |kerScaled L z q - kerScaled L z q'| ≤ Lk * dist q q') ∧
      (∀ q ∈ closedBall (baseCentre ρ) (3 * ρ / 16), |kerScaled L z q| ≤ kmax) ∧
      (∀ q ∈ closedBall (baseCentre ρ) (ρ / 8), kmin ≤ |kerScaled L z q|) := by
  set S := closedBall (baseCentre ρ) (3 * ρ / 16)
  have hneg : ∀ {s : ℝ} {q : (ℝ × ℝ) × (ℝ × ℝ)}, s < ρ / 4 → q ∈ closedBall (baseCentre ρ) s →
      q.1.1 < 0 ∧ q.2.1 < 0 := by
    intro s q hs hq
    obtain ⟨a, -, b, -⟩ := coords_of_mem_closedBall hq
    rw [abs_le] at a b
    exact ⟨by linarith, by linarith⟩
  have hS : ContDiffOn ℝ 1 (kerScaled L z) S := fun q hq =>
    (contDiffAt_kerScaled L z (hneg (by linarith) hq).2).contDiffWithinAt
  have hcpt : IsCompact S := isCompact_closedBall _ _
  obtain ⟨K, hK⟩ := hS.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) hcpt
  obtain ⟨kmax, hkmax⟩ := hcpt.exists_bound_of_continuousOn hS.continuousOn
  set B := closedBall (baseCentre ρ) (ρ / 8)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hBne : B.Nonempty := ⟨baseCentre ρ, mem_closedBall_self (by positivity)⟩
  have hBc : ContinuousOn (fun q => |kerScaled L z q|) B :=
    (hS.continuousOn.mono (closedBall_subset_closedBall (by linarith))).abs
  obtain ⟨q₁, hq₁, hmin⟩ := hB.exists_isMinOn hBne hBc
  have hk1 : 0 < |kerScaled L z q₁| := by
    obtain ⟨a, b⟩ := hneg (by linarith) hq₁
    exact abs_pos.2 (kerScaled_ne_zero L z a b)
  refine ⟨K, max kmax 0, |kerScaled L z q₁|, K.2, le_max_right _ _, hk1, fun q hq q' hq' => ?_,
    fun q hq => (by simpa using hkmax q hq : |kerScaled L z q| ≤ kmax).trans (le_max_left _ _),
    fun q hq => hmin hq⟩
  have := hK.dist_le_mul q hq q' hq'
  rwa [Real.dist_eq] at this


/-- The scaled point `(ê + t u, ê + t v)`, `ê = (L/2, z)`. -/
def edgeScale (L z t : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((L / 2, z) + t • q.1, (L / 2, z) + t • q.2)

/-- The product difference `s₁(x)s₁(w) − s₂(x)s₂(w)` of `edgeF`. -/
def edgeProd (L a₁ a₂ : ℝ) (l₁ l₂ : Fin 3 → ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  affineFn a₁ l₁ (xN L p.1) * affineFn a₁ l₁ (facePt (L / 2) p.2) -
    affineFn a₂ l₂ (xN L p.1) * affineFn a₂ l₂ (facePt (L / 2) p.2)

theorem edgeF_edgeScale (L z a₁ a₂ : ℝ) (l₁ l₂ : Fin 3 → ℝ) {t : ℝ} (ht : 0 < t)
    (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    edgeF L a₁ a₂ l₁ l₂ (edgeScale L z t q).1 (edgeScale L z t q).2 =
      edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t q) * kerScaled L z q / t ^ 3 / (2 * Real.pi) := by
  unfold edgeF edgeProd kerScaled edgeScale
  simp only
  rw [kerN_xN_scale L z q.1 q.2 ht]
  ring

theorem supNorm3_le_of {x : R3} {r : ℝ} (h0 : |x 0| ≤ r) (h1 : |x 1| ≤ r) (h2 : |x 2| ≤ r) :
    supNorm3 x ≤ r :=
  max_le h0 (max_le h1 h2)

theorem coord_le_dist (q q' : (ℝ × ℝ) × (ℝ × ℝ)) :
    |q.1.1 - q'.1.1| ≤ dist q q' ∧ |q.1.2 - q'.1.2| ≤ dist q q' ∧
      |q.2.1 - q'.2.1| ≤ dist q q' ∧ |q.2.2 - q'.2.2| ≤ dist q q' := by
  simp only [Prod.dist_eq, Real.dist_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- Scaled points of the base set are boundary-face points of the box. -/
theorem supNorm3_edgeScale_le {L z ρ t : ℝ} (hρ : 0 < ρ) (hρz : 9 * ρ ≤ L / 2 - |z|) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {q : (ℝ × ℝ) × (ℝ × ℝ)} (hq : q ∈ closedBall (baseCentre ρ) (3 * ρ / 16)) :
    supNorm3 (xN L (edgeScale L z t q).1) ≤ L / 2 ∧ supNorm3 (facePt (L / 2) (edgeScale L z t q).2)
        ≤ L / 2 := by
  obtain ⟨a, b, c, d⟩ := coords_of_mem_closedBall hq
  rw [abs_le] at a b c d
  have hz := abs_nonneg z
  have hL : 0 ≤ L / 2 := by linarith
  have k1 : ∀ x : ℝ, -(7 * ρ / 16) ≤ x → x ≤ 0 → |L / 2 + t * x| ≤ L / 2 := fun x h1 h2 => by
    rw [abs_le]; constructor <;> nlinarith
  have k2 : ∀ x : ℝ, |x| ≤ 3 * ρ / 16 → |z + t * x| ≤ L / 2 := fun x hx => by
    calc |z + t * x| ≤ |z| + |t * x| := abs_add_le _ _
      _ ≤ |z| + 1 * (3 * ρ / 16) := by
          rw [abs_mul, abs_of_nonneg ht0]; gcongr
      _ ≤ L / 2 := by linarith
  have hab : |L / 2| ≤ L / 2 := (abs_of_nonneg hL).le
  constructor
  · refine supNorm3_le_of ?_ ?_ ?_
    · simpa using hab
    · simpa [edgeScale] using k1 q.1.1 (by linarith) (by linarith)
    · simpa [edgeScale] using k2 q.1.2 (abs_le.2 ⟨b.1, b.2⟩)
  · refine supNorm3_le_of ?_ ?_ ?_
    · simpa [edgeScale] using k1 q.2.1 (by linarith) (by linarith)
    · simpa using hab
    · simpa [edgeScale] using k2 q.2.2 (abs_le.2 ⟨d.1, d.2⟩)

theorem abs_mul_sub_mul_le {x x' y y' B : ℝ} (hy : |y| ≤ B) (hx' : |x'| ≤ B) :
    |x * y - x' * y'| ≤ B * |x - x'| + B * |y - y'| := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h0 : 0 ≤ B := (abs_nonneg _).trans hy
  nlinarith [abs_nonneg (x - x'), abs_nonneg (y - y'), abs_nonneg x', abs_nonneg y]

/-- **The product difference on the scaled base set**: bounded by `A²` and `8A²`-Lipschitz,
uniformly in `t ∈ [0, 1]` and in the two layers. -/
theorem edgeProd_edgeScale_bounds {L z ρ t m A a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ} (hρ : 0 < ρ)
    (hρz : 9 * ρ ≤ L / 2 - |z|) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hv₁ : ∀ x : R3, supNorm3 x ≤ L / 2 → m ≤ affineFn a₁ l₁ x ∧ affineFn a₁ l₁ x ≤ A)
    (hv₂ : ∀ x : R3, supNorm3 x ≤ L / 2 → m ≤ affineFn a₂ l₂ x ∧ affineFn a₂ l₂ x ≤ A)
    (hm : 0 < m) (hl₁ : ∀ j, |l₁ j| ≤ A) (hl₂ : ∀ j, |l₂ j| ≤ A)
    {q q' : (ℝ × ℝ) × (ℝ × ℝ)} (hq : q ∈ closedBall (baseCentre ρ) (3 * ρ / 16))
    (hq' : q' ∈ closedBall (baseCentre ρ) (3 * ρ / 16)) :
    |edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t q)| ≤ A ^ 2 ∧
      |edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t q) - edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t q')| ≤
          8 * A ^ 2 * dist q q' := by
  obtain ⟨hN, hD⟩ := supNorm3_edgeScale_le (L := L) (z := z) hρ hρz ht0 ht1 hq
  obtain ⟨hN', hD'⟩ := supNorm3_edgeScale_le (L := L) (z := z) hρ hρz ht0 ht1 hq'
  have hA : 0 ≤ A := (abs_nonneg _).trans (hl₁ 0)
  have ab : ∀ {x : ℝ}, m ≤ x ∧ x ≤ A → |x| ≤ A := fun h =>
    (abs_of_pos (hm.trans_le h.1)).le.trans h.2
  obtain ⟨d1, d2, d3, d4⟩ := coord_le_dist q q'
  have slN : ∀ {a : ℝ} {l : Fin 3 → ℝ}, (∀ j, |l j| ≤ A) →
      |affineFn a l (xN L (edgeScale L z t q).1) - affineFn a l (xN L (edgeScale L z t q').1)| ≤
        2 * A * dist q q' := by
    intro a l hl
    rw [affineFn_xN, affineFn_xN]
    simp only [edgeScale, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have e : a + l 0 * (L / 2) + l 1 * (L / 2 + t * q.1.1) + l 2 * (z + t * q.1.2) -
        (a + l 0 * (L / 2) + l 1 * (L / 2 + t * q'.1.1) + l 2 * (z + t * q'.1.2)) =
        t * (l 1 * (q.1.1 - q'.1.1)) + t * (l 2 * (q.1.2 - q'.1.2)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg ht0]
    have := hl 1; have := hl 2
    have h1 : |l 1| * |q.1.1 - q'.1.1| ≤ A * dist q q' := mul_le_mul (hl 1) d1 (abs_nonneg _) hA
    have h2 : |l 2| * |q.1.2 - q'.1.2| ≤ A * dist q q' := mul_le_mul (hl 2) d2 (abs_nonneg _) hA
    have u1 := (mul_le_of_le_one_left (by positivity) ht1).trans h1
    have u2 := (mul_le_of_le_one_left (by positivity) ht1).trans h2
    linarith
  have slD : ∀ {a : ℝ} {l : Fin 3 → ℝ}, (∀ j, |l j| ≤ A) →
      |affineFn a l (facePt (L / 2) (edgeScale L z t q).2) - affineFn a l (facePt (L / 2)
          (edgeScale L z t q').2)|
        ≤ 2 * A * dist q q' := by
    intro a l hl
    rw [affineFn_facePt, affineFn_facePt]
    simp only [edgeScale, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have e : a + l 0 * (L / 2 + t * q.2.1) + l 1 * (L / 2) + l 2 * (z + t * q.2.2) -
        (a + l 0 * (L / 2 + t * q'.2.1) + l 1 * (L / 2) + l 2 * (z + t * q'.2.2)) =
        t * (l 0 * (q.2.1 - q'.2.1)) + t * (l 2 * (q.2.2 - q'.2.2)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg ht0]
    have h1 : |l 0| * |q.2.1 - q'.2.1| ≤ A * dist q q' := mul_le_mul (hl 0) d3 (abs_nonneg _) hA
    have h2 : |l 2| * |q.2.2 - q'.2.2| ≤ A * dist q q' := mul_le_mul (hl 2) d4 (abs_nonneg _) hA
    have u1 := (mul_le_of_le_one_left (by positivity) ht1).trans h1
    have u2 := (mul_le_of_le_one_left (by positivity) ht1).trans h2
    linarith
  obtain ⟨b1, b1'⟩ := hv₁ _ hN
  obtain ⟨b2, b2'⟩ := hv₁ _ hD
  obtain ⟨b3, b3'⟩ := hv₂ _ hN
  obtain ⟨b4, b4'⟩ := hv₂ _ hD
  constructor
  · unfold edgeProd
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul b1' b2' (hm.trans_le b2).le hA,
      mul_le_mul b3' b4' (hm.trans_le b4).le hA, mul_pos (hm.trans_le b1) (hm.trans_le b2),
      mul_pos (hm.trans_le b3) (hm.trans_le b4)]
  · unfold edgeProd
    have p1 := abs_mul_sub_mul_le (x := affineFn a₁ l₁ (xN L (edgeScale L z t q).1))
      (x' := affineFn a₁ l₁ (xN L (edgeScale L z t q').1))
      (y' := affineFn a₁ l₁ (facePt (L / 2) (edgeScale L z t q').2)) (ab (hv₁ _ hD)) (ab (hv₁ _
          hN'))
    have p2 := abs_mul_sub_mul_le (x := affineFn a₂ l₂ (xN L (edgeScale L z t q).1))
      (x' := affineFn a₂ l₂ (xN L (edgeScale L z t q').1))
      (y' := affineFn a₂ l₂ (facePt (L / 2) (edgeScale L z t q').2)) (ab (hv₂ _ hD)) (ab (hv₂ _
          hN'))
    have s1 := slN (a := a₁) hl₁
    have s2 := slD (a := a₁) hl₁
    have s3 := slN (a := a₂) hl₂
    have s4 := slD (a := a₂) hl₂
    set X1 := affineFn a₁ l₁ (xN L (edgeScale L z t q).1) * affineFn a₁ l₁ (facePt (L / 2)
        (edgeScale L z t q).2)
    set X1' := affineFn a₁ l₁ (xN L (edgeScale L z t q').1) *
      affineFn a₁ l₁ (facePt (L / 2) (edgeScale L z t q').2)
    set X2 := affineFn a₂ l₂ (xN L (edgeScale L z t q).1) * affineFn a₂ l₂ (facePt (L / 2)
        (edgeScale L z t q).2)
    set X2' := affineFn a₂ l₂ (xN L (edgeScale L z t q').1) *
      affineFn a₂ l₂ (facePt (L / 2) (edgeScale L z t q').2)
    have e : X1 - X2 - (X1' - X2') = (X1 - X1') - (X2 - X2') := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have q1 : A * (2 * A * dist q q') = 2 * A ^ 2 * dist q q' := by ring
    nlinarith [mul_le_mul_of_nonneg_left s1 hA, mul_le_mul_of_nonneg_left s2 hA,
      mul_le_mul_of_nonneg_left s3 hA, mul_le_mul_of_nonneg_left s4 hA]


/-- Undo the scaling: a point whose four coordinates are within `r` of `edgeScale t p` is
`edgeScale t q'` with
`q'` within `r / t` of `p`. -/
theorem exists_edgeScale_preimage (L z : ℝ) {t r : ℝ} (ht : 0 < t) {p q : (ℝ × ℝ) × (ℝ × ℝ)}
    (h1 : |q.1.1 - (edgeScale L z t p).1.1| ≤ r) (h2 : |q.1.2 - (edgeScale L z t p).1.2| ≤ r)
    (h3 : |q.2.1 - (edgeScale L z t p).2.1| ≤ r) (h4 : |q.2.2 - (edgeScale L z t p).2.2| ≤ r) :
    ∃ q', edgeScale L z t q' = q ∧ dist q' p ≤ r / t := by
  refine ⟨(t⁻¹ • (q.1 - (L / 2, z)), t⁻¹ • (q.2 - (L / 2, z))), ?_, ?_⟩
  · have ht' : t ≠ 0 := ht.ne'
    simp only [edgeScale, smul_smul, mul_inv_cancel₀ ht', one_smul, add_sub_cancel]
  · have key : ∀ {x y c : ℝ}, |x - (c + t * y)| ≤ r → |t⁻¹ * (x - c) - y| ≤ r / t := by
      intro x y c h
      have e : t⁻¹ * (x - c) - y = (x - (c + t * y)) / t := by field_simp; ring
      rw [e, abs_div, abs_of_pos ht]
      exact div_le_div_of_nonneg_right h ht.le
    simp only [edgeScale, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at h1 h2 h3 h4
    simp only [Prod.dist_eq, Real.dist_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    exact max_le (max_le (key h1) (key h2)) (max_le (key h3) (key h4))

theorem prodTest_nonneg {r : ℝ} (hr : 0 < r) (c : (ℝ × ℝ) × (ℝ × ℝ)) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    0 ≤ prodTest (bumpTest r c.1.1) (bumpTest r c.1.2) (bumpTest r c.2.1) (bumpTest r c.2.2) q := by
  unfold prodTest
  have h := bumpTest_nonneg hr
  exact mul_nonneg (mul_nonneg (h _ _) (h _ _)) (mul_nonneg (h _ _) (h _ _))

theorem coords_of_prodTest_ne {r : ℝ} (hr : 0 < r) {c q : (ℝ × ℝ) × (ℝ × ℝ)}
    (h : prodTest (bumpTest r c.1.1) (bumpTest r c.1.2) (bumpTest r c.2.1) (bumpTest r c.2.2) q
      ≠ 0) :
    |q.1.1 - c.1.1| ≤ r ∧ |q.1.2 - c.1.2| ≤ r ∧ |q.2.1 - c.2.1| ≤ r ∧ |q.2.2 - c.2.2| ≤ r := by
  unfold prodTest at h
  simp only [ne_eq, mul_eq_zero, not_or] at h
  have k : ∀ {x y : ℝ}, bumpTest r y x ≠ 0 → |x - y| ≤ r := fun hb => by
    by_contra hn
    exact hb (MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.bumpTest_eq_zero hr
        (not_le.1 hn).le)
  exact ⟨k h.1.1, k h.1.2, k h.2.1, k h.2.2⟩

/-- **Approximate identity.** If `F` is within `B` of `F c` at every point whose coordinates are
within `r` of `c`, the bump product of width `r` centred at `c` integrates `F` to within `B`. -/
theorem abs_sub_integral_prodTest_le {r B : ℝ} (hr : 0 < r)
    (c : (ℝ × ℝ) × (ℝ × ℝ)) {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hint : Integrable fun q => prodTest (bumpTest r c.1.1) (bumpTest r c.1.2) (bumpTest r c.2.1)
      (bumpTest r c.2.2) q * F q)
    (hcont : Continuous (prodTest (bumpTest r c.1.1) (bumpTest r c.1.2) (bumpTest r c.2.1)
      (bumpTest r c.2.2)))
    (hcpt : HasCompactSupport (prodTest (bumpTest r c.1.1) (bumpTest r c.1.2) (bumpTest r c.2.1)
      (bumpTest r c.2.2)))
    (hF : ∀ q, |q.1.1 - c.1.1| ≤ r → |q.1.2 - c.1.2| ≤ r → |q.2.1 - c.2.1| ≤ r →
      |q.2.2 - c.2.2| ≤ r → |F c - F q| ≤ B) :
    |F c - ∫ q, prodTest (bumpTest r c.1.1) (bumpTest r c.1.2) (bumpTest r c.2.1)
      (bumpTest r c.2.2) q * F q| ≤ B := by
  set f := prodTest (bumpTest r c.1.1) (bumpTest r c.1.2) (bumpTest r c.2.1) (bumpTest r c.2.2)
  have hf : Integrable f := hcont.integrable_of_hasCompactSupport hcpt
  have hmass : ∫ q, f q = 1 := by
    simp only [f]; rw [integral_prodTest]; simp [integral_bumpTest hr]
  have e1 : F c - ∫ q, f q * F q = ∫ q, (f q * F c - f q * F q) := by
    rw [integral_sub (hf.mul_const _) hint, integral_mul_const, hmass, one_mul]
  rw [e1]
  calc |∫ q, (f q * F c - f q * F q)| ≤ ∫ q, f q * B := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hf.mul_const B) (ae_of_all _ fun q => ?_)
        have hf0 : 0 ≤ f q := prodTest_nonneg hr c q
        rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf0]
        by_cases hq : f q = 0
        · simp [hq]
        · obtain ⟨a, b, d, e⟩ := coords_of_prodTest_ne hr hq
          exact mul_le_mul_of_nonneg_left (hF q a b d e) hf0
    _ = B := by rw [integral_mul_const, hmass, one_mul]


set_option maxHeartbeats 1600000 in
-- long chains of `field_simp`/`nlinarith` steps in one proof
/-- **Prop B (scaled approximate identity, noisy).** Near the edge, at scale `t`, the product
difference is bounded by `M₀ t³ + M₁ ε / t²¹`, uniformly over the class. -/
theorem exists_abs_edgeProd_le {L z ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρz : 9 * ρ ≤ L / 2 - |z|)
    {σ m A c C r : ℝ} (hσ0 : 0 < σ) (hσL : σ < L / 2) (hm : 0 < m) (hc : 0 < c) (hmA : m ≤ A)
    (hcC : c ≤ C) (hr : 5 * ρ ≤ r) {V_D V_N : Set R3}
    (hD : ∀ x, IsBoxBdryPoint L x → x 1 = L / 2 → x 0 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_D)
    (hN : ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → x 1 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_N) :
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ ∀ {γ₁ γ₂ s₁ s₂ : R3 → ℝ} {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
      (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
      (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
      (_hs₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁) (_hs₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂) {ε : ℝ},
      0 ≤ ε →
      LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N ε →
      ∀ p ∈ closedBall (baseCentre ρ) (ρ / 8), ∀ t : ℝ, 0 < t → t ≤ 1 →
        |edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t p)| ≤ M₀ * t ^ 3 + M₁ * ε / t ^ 21 := by
  obtain ⟨K, hK⟩ := exists_edgeF_product_bound_noisy (z := z) hL hρ hρz hσ0 hσL hm hc hmA hcC hr
    hD hN
  obtain ⟨Cb, hCb0, hCb⟩ := exists_boxNorm_sepTest_bump_le hL hσL
  obtain ⟨Lk, kmax, kmin, hLk, hkmax0, hkmin, hLip, hkmax, hkmin'⟩ := exists_kerScaled_bounds L z hρ
  have hA : 0 < A := hm.trans_le hmA
  set Lg := 8 * A ^ 2 * kmax + A ^ 2 * Lk with hLg
  have hLg0 : 0 ≤ Lg := by positivity
  have hpi : 0 < 2 * Real.pi := by positivity
  refine ⟨(2 * Real.pi * max K 0 + Lg * (ρ / 16)) / kmin,
    2 * Real.pi * Cb ^ 2 * (16 / ρ) ^ 6 / kmin, by positivity, by positivity,
    fun {γ₁ γ₂ s₁ s₂ a₁ a₂ l₁ l₂} hγ₁ hγ₂ hb₁ hb₂ hs₁ hs₂ {ε} hε hdata p hp t ht0 ht1 => ?_⟩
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
  have hA' := hK hγ₁ hγ₂ hb₁ hb₂ hs₁ hs₂ hdata _ _ _ _ hθ hη
  simp only [integral_abs_bumpTest hr'0, mul_one] at hA'
  have hG := hCb 1 hr'0 hr'1 c.2.1 c.2.2 (contDiff_one_of_top (contDiff_sepIn L σ hη))
  have hH := hCb 0 hr'0 hr'1 c.1.1 c.1.2 (contDiff_one_of_top (contDiff_sepOut L σ hθ))
  set I := ∫ q, prodTest (bumpTest r' c.1.1) (bumpTest r' c.1.2) (bumpTest r' c.2.1)
    (bumpTest r' c.2.2) q * edgeF L a₁ a₂ l₁ l₂ q.1 q.2 with hI
  have hIb : |I| ≤ max K 0 + ε * (Cb * r'⁻¹ ^ 3) * (Cb * r'⁻¹ ^ 3) := by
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
      max K 0 + ε * (Cb * r'⁻¹ ^ 3) * (Cb * r'⁻¹ ^ 3) + Lg * δ / t ^ 3 / (2 * Real.pi) := by
    have := abs_sub_abs_le_abs_sub (edgeF L a₁ a₂ l₁ l₂ c.1 c.2) I
    linarith
  rw [hcdef, edgeF_edgeScale L z a₁ a₂ l₁ l₂ ht0, abs_div, abs_div, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < t ^ 3), abs_of_pos hpi] at hE
  have hkp := hkmin' p hp
  have ht3' : 0 < t ^ 3 := by positivity
  set X := max K 0 + ε * (Cb * r'⁻¹ ^ 3) * (Cb * r'⁻¹ ^ 3) with hX
  have h2 : |edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t p)| * |kerScaled L z p| ≤ 2 * Real.pi * t ^ 3
      * X + Lg * δ := by
    rw [div_div, div_le_iff₀ (by positivity)] at hE
    refine hE.trans_eq ?_
    field_simp
  have h1 := (mul_le_mul_of_nonneg_left hkp (abs_nonneg _)).trans h2
  have eq1 : 2 * Real.pi * t ^ 3 * X + Lg * δ =
      ((2 * Real.pi * max K 0 + Lg * (ρ / 16)) / kmin * t ^ 3 +
        2 * Real.pi * Cb ^ 2 * (16 / ρ) ^ 6 / kmin * ε / t ^ 21) * kmin := by
    rw [hX, hr', hδ]
    field_simp
    ring
  exact le_of_mul_le_mul_right (h1.trans_eq eq1) hkmin


/-- On a ray from the edge point the product difference is a quadratic in the scale. -/
theorem edgeProd_edgeScale_quad (L z a₁ a₂ : ℝ) (l₁ l₂ : Fin 3 → ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    ∃ c₀ c₁ c₂ : ℝ, ∀ t, edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t p) = c₀ + c₁ * t + c₂ * t ^ 2 := by
  set X₁ := a₁ + l₁ 0 * (L / 2) + l₁ 1 * (L / 2) + l₁ 2 * z
  set X₂ := a₂ + l₂ 0 * (L / 2) + l₂ 1 * (L / 2) + l₂ 2 * z
  set U₁ := l₁ 1 * p.1.1 + l₁ 2 * p.1.2
  set U₂ := l₂ 1 * p.1.1 + l₂ 2 * p.1.2
  set V₁ := l₁ 0 * p.2.1 + l₁ 2 * p.2.2
  set V₂ := l₂ 0 * p.2.1 + l₂ 2 * p.2.2
  refine ⟨X₁ ^ 2 - X₂ ^ 2, X₁ * (U₁ + V₁) - X₂ * (U₂ + V₂), U₁ * V₁ - U₂ * V₂, fun t => ?_⟩
  simp only [edgeProd, edgeScale, affineFn_xN, affineFn_facePt, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, X₁, X₂, U₁, U₂, V₁, V₂]
  ring

theorem rpow_inv24_pow (ε : ℝ) (hε : 0 ≤ ε) : (ε ^ (1 / 24 : ℝ)) ^ 24 = ε := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hε]; norm_num

/-- **Prop C.** From the scaled bound at `t = τ, 2τ, 3τ`, `τ = ε^{1/24}/3`: the product difference
on the base discs is at most `17 (9 M₀ + 3²³ M₁) ε^{1/24}`. -/
theorem abs_edgeProd_one_le {L z a₁ a₂ M₀ M₁ ε : ℝ} {l₁ l₂ : Fin 3 → ℝ} {p : (ℝ × ℝ) × (ℝ × ℝ)}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hB : ∀ t : ℝ, 0 < t → t ≤ 1 → |edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z t p)| ≤ M₀ * t ^ 3 + M₁ *
        ε / t ^ 21) :
    |edgeProd L a₁ a₂ l₁ l₂ (edgeScale L z 1 p)| ≤ 17 * (9 * M₀ + 3 ^ 23 * M₁) * ε ^ (1 / 24 : ℝ)
        := by
  obtain ⟨c₀, c₁, c₂, hq⟩ := edgeProd_edgeScale_quad L z a₁ a₂ l₁ l₂ p
  set e := ε ^ (1 / 24 : ℝ) with he
  have he0 : 0 < e := Real.rpow_pos_of_pos hε _
  have he1 : e ≤ 1 := Real.rpow_le_one hε.le hε1 (by norm_num)
  have he24 : e ^ 24 = ε := rpow_inv24_pow ε hε.le
  set τ := e / 3 with hτ
  have hτ0 : 0 < τ := by positivity
  set E := M₀ * (3 * τ) ^ 3 + M₁ * ε / τ ^ 21 with hE
  have hk : ∀ k : ℝ, 1 ≤ k → k ≤ 3 → |c₀ + c₁ * (k * τ) + c₂ * (k * τ) ^ 2| ≤ E := by
    intro k hk1 hk3
    have ht0 : 0 < k * τ := by positivity
    have ht1 : k * τ ≤ 1 := by rw [hτ]; nlinarith
    rw [← hq]
    refine (hB _ ht0 ht1).trans ?_
    have a1 : M₀ * (k * τ) ^ 3 ≤ M₀ * (3 * τ) ^ 3 := by
      gcongr
    have a2 : M₁ * ε / (k * τ) ^ 21 ≤ M₁ * ε / τ ^ 21 := by
      gcongr
      nlinarith
    linarith
  have h1 := hk 1 le_rfl (by norm_num)
  have h3 := hk 3 (by norm_num) le_rfl
  have h2 := hk 2 (by norm_num) (by norm_num)
  rw [one_mul] at h1
  have hQ := abs_quadratic_one_le hτ0 (by rw [hτ]; linarith) h1 h2 h3
  rw [hq 1, one_pow, mul_one, mul_one]
  refine hQ.trans_eq ?_
  rw [hE, hτ, ← he24]
  field_simp
  ring


theorem dist_sub_edge (L z ρ : ℝ) (y : ℝ × ℝ) :
    dist (y - (L / 2, z)) (-(ρ / 4), 0) = dist y (L / 2 - ρ / 4, z) := by
  simp only [Prod.dist_eq, Real.dist_eq, Prod.fst_sub, Prod.snd_sub]
  congr 2 <;> ring_nf

theorem supNorm3_xN_le {L z ρ : ℝ} (hρz : 9 * ρ ≤ L / 2 - |z|) (hρ : 0 < ρ) {y : ℝ × ℝ}
    (hy : dist y (L / 2 - ρ / 4, z) ≤ ρ / 4) :
    supNorm3 (xN L y) ≤ L / 2 ∧ supNorm3 (facePt (L / 2) y) ≤ L / 2 := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le] at hy
  have hz := abs_nonneg z
  have hL : 0 ≤ L / 2 := by linarith
  have h1 : |y.1| ≤ L / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : |y.2| ≤ L / 2 := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le z, le_abs_self z]
  have h0 : |L / 2| ≤ L / 2 := (abs_of_nonneg hL).le
  exact ⟨supNorm3_le_of (by simpa using h0) (by simpa using h1) (by simpa using h2),
    supNorm3_le_of (by simpa using h1) (by simpa using h0) (by simpa using h2)⟩

set_option maxHeartbeats 1600000 in
-- long chains of `field_simp`/`nlinarith` steps in one proof
/-- **PS1: the two affine layers are Hölder-close.** Noisy adjacent-face data (`ε`-close on
`V_D × V_N`, which contain the radius-`r` half-discs at the edge point `(L/2, L/2, z)`) force
`LayersClose L σ (K₁ ε^{1/24})`, with `K₁ ≥ 1` depending only on the class and the geometry. -/
theorem exists_layersClose_of_adjacent_data {L z r : ℝ} (hL : 0 < L) (hz : |z| < L / 2)
    (hr0 : 0 < r) {σ m A c C : ℝ} (hσ0 : 0 < σ) (hσL : σ < L / 2) (hm : 0 < m) (hc : 0 < c)
    (hmA : m ≤ A) (hcC : c ≤ C) {V_D V_N : Set R3}
    (hD : ∀ x, IsBoxBdryPoint L x → x 1 = L / 2 → x 0 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_D)
    (hN : ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → x 1 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_N) :
    ∃ K₁ : ℝ, 1 ≤ K₁ ∧ ∀ {γ₁ γ₂ s₁ s₂ : R3 → ℝ} {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
      (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
      (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
      (_hs₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁) (_hs₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂) {ε : ℝ},
      0 < ε → ε ≤ 1 →
      LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N ε →
      LayersClose L σ (K₁ * ε ^ (1 / 24 : ℝ)) s₁ s₂ l₁ l₂ := by
  set ρ := min (min (r / 5) ((L / 2 - |z|) / 9)) 1 with hρdef
  have hρ : 0 < ρ := lt_min (lt_min (by positivity) (by linarith)) one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρz : 9 * ρ ≤ L / 2 - |z| := by
    have := (min_le_left _ _).trans (min_le_right (r / 5) ((L / 2 - |z|) / 9)) |>.trans_eq' hρdef
    linarith
  have hr5 : 5 * ρ ≤ r := by
    have := (min_le_left _ _).trans (min_le_left (r / 5) ((L / 2 - |z|) / 9)) |>.trans_eq' hρdef
    linarith
  obtain ⟨M₀, M₁, hM₀, hM₁, hB⟩ := exists_abs_edgeProd_le hL hρ hρ1 hρz hσ0 hσL hm hc hmA hcC hr5
    hD hN
  set KP := 17 * (9 * M₀ + 3 ^ 23 * M₁) with hKP
  have hKP0 : 0 ≤ KP := by positivity
  have hA : 0 < A := hm.trans_le hmA
  have hS0 : 0 ≤ s5SlopeConst ρ m A := by unfold s5SlopeConst; positivity
  have hC0 : 0 ≤ s5Const L ρ m A := by unfold s5Const; positivity
  set K₁ := max 1 ((s5Const L ρ m A + 3 * (L / 2) * s5SlopeConst ρ m A + s5SlopeConst ρ m A) * KP)
    with hK₁
  refine ⟨K₁, le_max_left _ _, fun {γ₁ γ₂ s₁ s₂ a₁ a₂ l₁ l₂} hγ₁ hγ₂ hb₁ hb₂ hs₁ hs₂ {ε} hε hε1
    hdata => ?_⟩
  set η := KP * ε ^ (1 / 24 : ℝ) with hη
  have he0 : 0 ≤ ε ^ (1 / 24 : ℝ) := Real.rpow_nonneg hε.le _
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
    have h := abs_edgeProd_one_le hM₀ hM₁ hε hε1 (hB hγ₁ hγ₂ hb₁ hb₂ hs₁ hs₂ hε.le hdata p hp)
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
      K₁ * ε ^ (1 / 24 : ℝ) := by
    rw [hη, ← mul_assoc]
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

end Scaled

end MathlibExt.Analysis.Scattering.AdjacentFaceStability3D
