/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.PDE.CoordReflectWeyl
public import MathlibExt.Analysis.Scattering.PartialDataSingleFaceWeylBall3D
public import MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D

/-!
# Weyl's lemma up to a flat face of the cube (AH106a adjacent-face, piece P1)

`w ∈ H¹₀(Q_L)` is weakly harmonic near a point `p` of the face `{x_k = L/2}` (test functions
supported in a ball around `p` that vanish on `∂Q_L`). Then the odd reflection of `w` across
the face is weakly harmonic in the whole ball, so it agrees a.e. on the half ball with a smooth
harmonic function. In particular `w` is smooth up to the face near `p`.

No Green function and no trace theory are used: the zero trace enters only through
`h10_ibp_free_test` (integration by parts for `H¹₀` against any `C¹` test function), applied to
the odd test function `φ - φ ∘ ρ`.

## Results

* `integral_box_mul_laplacian_eq_neg_bilin`: `∫_Q w Δψ = -B₁(w, ψ)` for `w ∈ H¹₀`, any `ψ ∈ C^∞`
  with compact support.
* `exists_smooth_harmonic_rep_face_ball`: the face version of Weyl's lemma.
* `exists_smooth_harmonic_rep_edge_ball`: the edge version. Near a point of the edge
  `{x₀ = x₁ = L/2}`, the double odd reflection `edgeRefl` (odd across both faces) of `w` agrees
  a.e. with a smooth harmonic function; the test function is `φ - φ∘ρ₀ - φ∘ρ₁ + φ∘ρ₀∘ρ₁`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Metric Set
open _root_.InnerProductSpace Laplacian
open scoped ContDiff RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.FaceReflectionWeyl3D

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceWeylBall3D
open MathlibExt.Analysis.PDE.WeylLemmaBall
open MathlibExt.Analysis.PDE.CoordReflectWeyl

/-- The `0`-th component (the function itself) of an `H¹(Q_L)` element. -/
abbrev val0 {L : ℝ} (w : H1Box3 L) (x : R3) : ℝ := (w.1 x : EuclideanSpace ℝ (Fin 4)) 0

theorem abs_sub_lt_of_mem_ball' {x p : R3} {r : ℝ} (hx : x ∈ ball p r) (k : Fin 3) :
    |x k - p k| < r := by
  have := (PiLp.norm_apply_le (x - p) k).trans_lt (mem_ball_iff_norm.1 hx)
  simpa [Real.norm_eq_abs] using this

theorem inner_b3 (j : Fin 3) (x : R3) : ⟪b3 j, x⟫ = x j := by
  simp [b3, EuclideanSpace.inner_single_left]

theorem continuous_laplacian_real {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) : Continuous (Δ φ) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis φ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_eval_const _).comp (hφ.continuous_iteratedFDeriv le_rfl)

theorem laplacian_eq_zero_of_notMem_tsupport {φ : R3 → ℝ} {x : R3} (hx : x ∉ tsupport φ) :
    Δ φ x = 0 := by
  have hev : φ =ᶠ[nhds x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const]; rfl

theorem tsupport_laplacian_subset (φ : R3 → ℝ) : tsupport (Δ φ) ⊆ tsupport φ :=
  closure_minimal (fun x hx => by
    by_contra h
    exact hx (laplacian_eq_zero_of_notMem_tsupport h)) (isClosed_tsupport φ)

/-- **`∫_Q w Δψ = -B₁(w, ψ)` for `w ∈ H¹₀`.** No boundary condition on `ψ`. -/
theorem integral_box_mul_laplacian_eq_neg_bilin {L : ℝ} (hL : 0 < L) {w : H1Box3 L}
    (hw : w ∈ H10Box3 L hL) {ψ : R3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∫ x in boxSetND b3 L, val0 w x * Δ ψ x =
      -h1AnisoBilin L (fun _ => 1) w (embH1 L hL ψ (contDiff_one_of_top hψ)) := by
  set g : Fin 4 → R3 → ℝ := fun k x => (w.1 x : EuclideanSpace ℝ (Fin 4)) k with hgdef
  have hψ2 : ContDiff ℝ 2 ψ := contDiff_two_of_top' hψ
  set ψd : Fin 3 → R3 → ℝ := fun i x => gradVec ψ x i with hψddef
  have hψds : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψd i) := fun i => contDiff_fderiv_apply' hψ _
  have hψdc : ∀ i, HasCompactSupport (ψd i) := fun i => hasCompactSupport_fderiv_apply' hψc _
  set χ : Fin 3 → R3 → ℝ := fun i x => gradVec (ψd i) x i with hχdef
  have hχs : ∀ i, Continuous (χ i) := fun i => (contDiff_fderiv_apply' (hψds i) _).continuous
  have hχc : ∀ i, HasCompactSupport (χ i) := fun i => hasCompactSupport_fderiv_apply' (hψdc i) _
  have hlap : ∀ x, Δ ψ x = ∑ i, χ i x := by
    intro x
    rw [laplacian_eq_sum_secondDeriv hψ2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [secondDeriv, hχdef, hψddef, gradVec, EuclideanSpace.basisFun_apply]
  have hbil : h1AnisoBilin L (fun _ => 1) w (embH1 L hL ψ (contDiff_one_of_top hψ)) =
      ∫ x, ∑ i, g i.succ x * ψd i x ∂(μBox3 L) := by
    unfold h1AnisoBilin
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L
      (continuous_jet4 (contDiff_one_of_top hψ))).coeFn_toLp] with x hx
    change dotProduct _ ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec (fun j : Fin 3 =>
      ((memLp_two_μBox3_of_continuous L
        (continuous_jet4 (contDiff_one_of_top hψ))).toLp (jet4 ψ) x) j.succ)) = _
    rw [hx, Matrix.one_mulVec]
    simp [dotProduct, jet4, hgdef, hψddef]
  have hterm : ∀ i, ∫ x, g i.succ x * ψd i x ∂(μBox3 L) = -∫ x, g 0 x * χ i x ∂(μBox3 L) := by
    intro i
    have h := h10_ibp_free_test hL hw (contDiff_one_of_top (hψds i)) i
    rw [integral_add (integrable_component_mul w i.succ (hψds i).continuous (hψdc i))
      (integrable_component_mul w 0 (hχs i) (hχc i))] at h
    simp only [hgdef, hχdef] at h ⊢
    linarith
  rw [hbil, integral_finsetSum _ fun i _ =>
    integrable_component_mul w i.succ (hψds i).continuous (hψdc i)]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun i _ => integrable_component_mul w 0 (hχs i) (hχc i), neg_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hlap, Finset.mul_sum, val0]

section Face

variable {L : ℝ} (hL : 0 < L) {k : Fin 3} {p : R3} {r : ℝ}

/-- The geometric hypothesis: `p` lies on the plane `{x_k = L/2}` and the ball `B(p, r)` meets no
other face of the cube. -/
structure FaceBall (L : ℝ) (k : Fin 3) (p : R3) (r : ℝ) : Prop where
  pos : 0 < r
  on_face : p k = L / 2
  r_le : r ≤ L
  side : ∀ j, j ≠ k → |p j| + r ≤ L / 2

theorem FaceBall.coord_lt (h : FaceBall L k p r) {x : R3} (hx : x ∈ ball p r) {j : Fin 3}
    (hj : j ≠ k) : |x j| < L / 2 := by
  have h1 := abs_sub_lt_of_mem_ball' hx j
  have h2 := h.side j hj
  have h3 : |x j| ≤ |x j - p j| + |p j| := by
    calc |x j| = |(x j - p j) + p j| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  linarith

theorem FaceBall.lower_lt (h : FaceBall L k p r) {x : R3} (hx : x ∈ ball p r) : -L / 2 < x k := by
  have h1 := abs_sub_lt_of_mem_ball' hx k
  rw [h.on_face, abs_lt] at h1
  have := h.r_le
  linarith [h1.1]

/-- In the ball, the closed lower half-space and the box coincide. -/
theorem FaceBall.mem_box_iff (h : FaceBall L k p r) {x : R3} (hx : x ∈ ball p r) :
    x ∈ boxSetND b3 L ↔ x ∈ lowerHalf k (L / 2) := by
  constructor
  · intro hb
    have := hb k
    rw [inner_b3] at this
    exact this.2
  · intro hlow j
    rw [inner_b3]
    by_cases hj : j = k
    · subst hj; exact ⟨h.lower_lt hx, hlow⟩
    · have := h.coord_lt hx hj
      rw [abs_lt] at this
      exact ⟨by linarith [this.1], this.2.le⟩

theorem FaceBall.reflect_mem (h : FaceBall L k p r) {x : R3} (hx : x ∈ ball p r) :
    coordReflect k (L / 2) x ∈ ball p r := by
  have hp : coordReflect k (L / 2) p = p := coordReflect_eq_self_iff.2 h.on_face
  rw [mem_ball, ← hp, dist_coordReflect]
  exact hx

/-- The odd test function `φ - φ ∘ ρ` of a test function supported in the ball. -/
def oddTest (k : Fin 3) (L : ℝ) (φ : R3 → ℝ) (x : R3) : ℝ := φ x - φ (coordReflect k (L / 2) x)

theorem contDiff_oddTest {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (oddTest k L φ) :=
  hφ.sub (hφ.comp (contDiff_coordReflect k _))

theorem FaceBall.tsupport_oddTest (h : FaceBall L k p r) {φ : R3 → ℝ}
    (hφ : tsupport φ ⊆ ball p r) : tsupport (oddTest k L φ) ⊆ ball p r := by
  have h1 : tsupport (fun x => φ (coordReflect k (L / 2) x)) ⊆ ball p r := by
    have : tsupport (fun x => φ (coordReflect k (L / 2) x)) =
        coordReflect k (L / 2) ⁻¹' tsupport φ := by
      have := tsupport_comp_eq_preimage φ (coordReflectHomeo k (L / 2))
      exact this
    rw [this]
    intro x hx
    have := h.reflect_mem (hφ hx)
    rwa [coordReflect_coordReflect] at this
  exact (tsupport_sub _ _).trans (union_subset hφ h1)

theorem oddTest_of_eq {φ : R3 → ℝ} {x : R3} (hx : x k = L / 2) : oddTest k L φ x = 0 := by
  unfold oddTest; rw [coordReflect_eq_self_iff.2 hx, sub_self]

include hL in
theorem FaceBall.vanishesBoxBdryR_oddTest (h : FaceBall L k p r) {φ : R3 → ℝ}
    (hφ : tsupport φ ⊆ ball p r) : VanishesBoxBdryR L (oddTest k L φ) := by
  have key : ∀ (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ), |t| = L / 2 →
      oddTest k L φ (boxPoint b3 j t y) = 0 := by
    intro j t y ht
    by_contra hne
    have hmem := h.tsupport_oddTest hφ (subset_tsupport _ hne)
    have hin : (boxPoint b3 j t y) j = t := by
      have := boxCoordEquiv_inner b3 (j.insertNth t y) j
      rw [Fin.insertNth_apply_same, inner_b3] at this
      exact this
    by_cases hj : j = k
    · subst hj
      have hlow := h.lower_lt hmem
      rw [hin] at hlow
      have ht' : t = L / 2 := by
        rcases abs_eq (by positivity : (0 : ℝ) ≤ L / 2) |>.1 ht with h' | h'
        · exact h'
        · exfalso; rw [h'] at hlow; linarith
      exact hne (oddTest_of_eq (by rw [hin, ht']))
    · have := h.coord_lt hmem hj
      rw [hin, ht] at this
      exact lt_irrefl _ this
  intro j y _
  refine ⟨key j _ y ?_, key j _ y ?_⟩
  · rw [abs_div, abs_of_pos hL]; norm_num
  · rw [abs_div, abs_neg, abs_of_pos hL]; norm_num

include hL in
/-- **Weyl's lemma up to a flat face.** `w ∈ H¹₀(Q_L)`, weakly harmonic against test functions
supported in `B(p, r)` that vanish on `∂Q_L`, where `p` lies on the face `{x_k = L/2}` and the
ball meets no other face. Then the odd reflection of `w` across the face agrees a.e. on
`B(p, r/2)` with a smooth function that is harmonic there. -/
theorem exists_smooth_harmonic_rep_face_ball {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (h : FaceBall L k p r)
    (hharm : ∀ ψ : R3 → ℝ, ∀ hψ : ContDiff ℝ ∞ ψ, tsupport ψ ⊆ ball p r →
      VanishesBoxBdryR L ψ →
        h1AnisoBilin L (fun _ => 1) w (embH1 L hL ψ (contDiff_one_of_top hψ)) = 0) :
    ∃ U : R3 → ℝ, ContDiff ℝ ∞ U ∧ (∀ x ∈ ball p (r / 2), Δ U x = 0) ∧
      ∀ᵐ x ∂(volume.restrict (ball p (r / 2))), U x = oddRefl k (L / 2) (val0 w) x := by
  set u := val0 w with hudef
  have hu_box : IntegrableOn u (boxSetND b3 L) := integrable_component w 0
  -- on the ball, the lower-half indicator of `u` is the box indicator
  have hind : ∀ x ∈ ball p r, (lowerHalf k (L / 2)).indicator u x =
      (boxSetND b3 L).indicator u x := fun x hx => by
    by_cases hxl : x ∈ lowerHalf k (L / 2)
    · rw [indicator_of_mem hxl, indicator_of_mem ((h.mem_box_iff hx).2 hxl)]
    · rw [indicator_of_notMem hxl, indicator_of_notMem fun hb => hxl ((h.mem_box_iff hx).1 hb)]
  have hint_ind : Integrable ((boxSetND b3 L).indicator u) :=
    (integrable_indicator_iff (measurableSet_boxSetND b3 L)).2 hu_box
  -- integrability against a continuous function supported in the ball
  have hint_mul : ∀ f : R3 → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ ball p r →
      Integrable (fun x => (lowerHalf k (L / 2)).indicator u x * f x) := by
    intro f hf hfc hfs
    have heq : (fun x => (lowerHalf k (L / 2)).indicator u x * f x) =
        fun x => (boxSetND b3 L).indicator u x * f x := funext fun x => by
      by_cases hx : x ∈ ball p r
      · rw [hind x hx]
      · rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hfs h')), mul_zero, mul_zero]
    rw [heq]
    obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
    exact hint_ind.mul_bdd hf.aestronglyMeasurable (ae_of_all _ hC)
  have hweak : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball p r →
      ∫ y in ball p r, oddRefl k (L / 2) u y * Δ φ y = 0 := by
    intro φ hφ hsupp
    have hφ2 : ContDiff ℝ 2 φ := contDiff_two_of_top' hφ
    have hφc : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p r)
        ((subset_tsupport _).trans (hsupp.trans ball_subset_closedBall))
    have hΔs : tsupport (Δ φ) ⊆ ball p r := (tsupport_laplacian_subset φ).trans hsupp
    have hΔc : HasCompactSupport (Δ φ) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p r)
        ((subset_tsupport _).trans (hΔs.trans ball_subset_closedBall))
    have hΔcont : Continuous (Δ φ) := continuous_laplacian_real hφ2
    -- the reflected Laplacian is supported in the ball too
    have hΔρs : tsupport (fun x => Δ φ (coordReflect k (L / 2) x)) ⊆ ball p r := by
      have : tsupport (fun x => Δ φ (coordReflect k (L / 2) x)) =
          coordReflect k (L / 2) ⁻¹' tsupport (Δ φ) :=
        tsupport_comp_eq_preimage (Δ φ) (coordReflectHomeo k (L / 2))
      rw [this]
      intro x hx
      have := h.reflect_mem (hΔs hx)
      rwa [coordReflect_coordReflect] at this
    have hΔρc : HasCompactSupport (fun x => Δ φ (coordReflect k (L / 2) x)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p r)
        ((subset_tsupport _).trans (hΔρs.trans ball_subset_closedBall))
    have hψ := contDiff_oddTest (k := k) (L := L) hφ
    have hψs := h.tsupport_oddTest hsupp
    have hψc : HasCompactSupport (oddTest k L φ) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p r)
        ((subset_tsupport _).trans (hψs.trans ball_subset_closedBall))
    have hΔψs : tsupport (Δ (oddTest k L φ)) ⊆ ball p r :=
      (tsupport_laplacian_subset _).trans hψs
    -- step 1: from the ball to the whole space
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [laplacian_eq_zero_of_notMem_tsupport (φ := φ) (fun h' => hx (hsupp h')), mul_zero]]
    -- step 2: the reflection identity
    rw [integral_oddRefl_mul_laplacian k (L / 2) hφ2
      (hint_mul _ hΔcont hΔc hΔs)
      (hint_mul _ (hΔcont.comp (continuous_coordReflect k _)) hΔρc hΔρs)]
    -- step 3: back to the box
    have hstep : (fun x => (lowerHalf k (L / 2)).indicator u x *
          Δ (fun y => φ y - φ (coordReflect k (L / 2) y)) x) =
        (boxSetND b3 L).indicator (fun x => u x * Δ (oddTest k L φ) x) := funext fun x => by
      change _ * Δ (oddTest k L φ) x = _
      by_cases hx : x ∈ ball p r
      · rw [hind x hx, ← indicator_mul_left]
      · rw [laplacian_eq_zero_of_notMem_tsupport (φ := oddTest k L φ) (fun h' => hx (hψs h')),
          mul_zero]
        by_cases hb : x ∈ boxSetND b3 L
        · rw [indicator_of_mem hb, laplacian_eq_zero_of_notMem_tsupport (φ := oddTest k L φ)
            (fun h' => hx (hψs h')), mul_zero]
        · rw [indicator_of_notMem hb]
    rw [hstep, integral_indicator (measurableSet_boxSetND b3 L),
      integral_box_mul_laplacian_eq_neg_bilin hL hw hψ hψc,
      hharm _ hψ hψs (h.vanishesBoxBdryR_oddTest hL hsupp), neg_zero]
  have hint_odd : IntegrableOn (oddRefl k (L / 2) u) (ball p r) := by
    have h1 : IntegrableOn ((lowerHalf k (L / 2)).indicator u) (ball p r) :=
      (hint_ind.integrableOn (s := ball p r)).congr_fun (fun x hx => (hind x hx).symm)
        measurableSet_ball
    have h2 : IntegrableOn (fun x => (lowerHalf k (L / 2)).indicator u (coordReflect k (L / 2) x))
        (ball p r) := by
      have hpre : coordReflect k (L / 2) ⁻¹' ball p r = ball p r := by
        ext x
        constructor
        · intro hx
          have := h.reflect_mem hx
          rwa [coordReflect_coordReflect] at this
        · exact h.reflect_mem
      have := ((measurePreserving_coordReflect k (L / 2)).integrableOn_comp_preimage
        (coordReflectEquiv k (L / 2)).measurableEmbedding).2 h1
      rwa [hpre] at this
    exact h1.sub h2
  exact exists_smooth_harmonic_rep_ball_of_weak h.pos hint_odd hweak

end Face

section Edge

variable {L : ℝ} (hL : 0 < L) {p : R3} {r : ℝ}

/-- The geometric hypothesis at the edge `{x₀ = x₁ = L/2}`: `p` lies on the edge and the ball
meets no face other than the two through the edge. -/
structure EdgeBall (L : ℝ) (p : R3) (r : ℝ) : Prop where
  pos : 0 < r
  on0 : p 0 = L / 2
  on1 : p 1 = L / 2
  r_le : r ≤ L
  side : |p 2| + r ≤ L / 2

/-- Shorthand for the two reflections. -/
abbrev ρ0 (L : ℝ) : R3 → R3 := coordReflect (0 : Fin 3) (L / 2)
abbrev ρ1 (L : ℝ) : R3 → R3 := coordReflect (1 : Fin 3) (L / 2)

theorem EdgeBall.fix0 (h : EdgeBall L p r) : ρ0 L p = p := coordReflect_eq_self_iff.2 h.on0
theorem EdgeBall.fix1 (h : EdgeBall L p r) : ρ1 L p = p := coordReflect_eq_self_iff.2 h.on1

theorem EdgeBall.mem0 (h : EdgeBall L p r) {x : R3} (hx : x ∈ ball p r) : ρ0 L x ∈ ball p r := by
  rw [mem_ball, ← h.fix0, dist_coordReflect]; exact hx

theorem EdgeBall.mem1 (h : EdgeBall L p r) {x : R3} (hx : x ∈ ball p r) : ρ1 L x ∈ ball p r := by
  rw [mem_ball, ← h.fix1, dist_coordReflect]; exact hx

theorem EdgeBall.coord2_lt (h : EdgeBall L p r) {x : R3} (hx : x ∈ ball p r) : |x 2| < L / 2 := by
  have h1 := abs_sub_lt_of_mem_ball' hx 2
  have h3 : |x 2| ≤ |x 2 - p 2| + |p 2| := by
    calc |x 2| = |(x 2 - p 2) + p 2| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  linarith [h.side]

theorem EdgeBall.lower_lt (h : EdgeBall L p r) {x : R3} (hx : x ∈ ball p r) {j : Fin 3}
    (hj : j = 0 ∨ j = 1) : -L / 2 < x j := by
  have h1 := abs_sub_lt_of_mem_ball' hx j
  have hpj : p j = L / 2 := by rcases hj with rfl | rfl; exacts [h.on0, h.on1]
  rw [hpj, abs_lt] at h1
  have := h.r_le
  linarith [h1.1]

theorem EdgeBall.mem_box_iff (h : EdgeBall L p r) {x : R3} (hx : x ∈ ball p r) :
    x ∈ boxSetND b3 L ↔ x ∈ lowerHalf 0 (L / 2) ∧ x ∈ lowerHalf 1 (L / 2) := by
  constructor
  · intro hb
    have h0 := hb 0
    have h1 := hb 1
    rw [inner_b3] at h0 h1
    exact ⟨h0.2, h1.2⟩
  · rintro ⟨h0, h1⟩ j
    rw [inner_b3]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with hj | hj | hj
    · subst hj; exact ⟨h.lower_lt hx (Or.inl rfl), h0⟩
    · subst hj; exact ⟨h.lower_lt hx (Or.inr rfl), h1⟩
    · subst hj
      have := h.coord2_lt hx
      rw [abs_lt] at this
      exact ⟨by linarith [this.1], this.2.le⟩

/-- The doubly odd test function. -/
def edgeTest (L : ℝ) (φ : R3 → ℝ) (x : R3) : ℝ :=
  φ x - φ (ρ0 L x) - φ (ρ1 L x) + φ (ρ0 L (ρ1 L x))

theorem contDiff_edgeTest {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (edgeTest L φ) :=
  ((hφ.sub (hφ.comp (contDiff_coordReflect _ _))).sub (hφ.comp (contDiff_coordReflect _ _))).add
    (hφ.comp ((contDiff_coordReflect _ _).comp (contDiff_coordReflect _ _)))

theorem tsupport_comp_reflect_subset {φ : R3 → ℝ} {k : Fin 3} {S : Set R3}
    (hS : ∀ x ∈ S, coordReflect k (L / 2) x ∈ S) (hφ : tsupport φ ⊆ S) :
    tsupport (fun x => φ (coordReflect k (L / 2) x)) ⊆ S := by
  have : tsupport (fun x => φ (coordReflect k (L / 2) x)) =
      coordReflect k (L / 2) ⁻¹' tsupport φ :=
    tsupport_comp_eq_preimage φ (coordReflectHomeo k (L / 2))
  rw [this]
  intro x hx
  have := hS _ (hφ hx)
  rwa [coordReflect_coordReflect] at this

theorem EdgeBall.tsupport_edgeTest (h : EdgeBall L p r) {φ : R3 → ℝ}
    (hφ : tsupport φ ⊆ ball p r) : tsupport (edgeTest L φ) ⊆ ball p r := by
  have h0 := tsupport_comp_reflect_subset (k := 0) (fun x hx => h.mem0 hx) hφ
  have h1 := tsupport_comp_reflect_subset (k := 1) (fun x hx => h.mem1 hx) hφ
  have h01 := tsupport_comp_reflect_subset (k := 1) (fun x hx => h.mem1 hx) h0
  refine (tsupport_add _ _).trans (union_subset ((tsupport_sub _ _).trans (union_subset
    ((tsupport_sub _ _).trans (union_subset hφ h0)) h1)) h01)

theorem edgeTest_of_eq0 {φ : R3 → ℝ} {x : R3} (hx : x 0 = L / 2) : edgeTest L φ x = 0 := by
  have h0 : ρ0 L x = x := coordReflect_eq_self_iff.2 hx
  have h1 : ρ0 L (ρ1 L x) = ρ1 L x := coordReflect_eq_self_iff.2 (by
    rw [coordReflect_apply_ne (show (0 : Fin 3) ≠ 1 by decide)]; exact hx)
  unfold edgeTest; rw [h0, h1]; ring

theorem edgeTest_of_eq1 {φ : R3 → ℝ} {x : R3} (hx : x 1 = L / 2) : edgeTest L φ x = 0 := by
  have h1 : ρ1 L x = x := coordReflect_eq_self_iff.2 hx
  unfold edgeTest; rw [h1]; ring

include hL in
theorem EdgeBall.vanishesBoxBdryR_edgeTest (h : EdgeBall L p r) {φ : R3 → ℝ}
    (hφ : tsupport φ ⊆ ball p r) : VanishesBoxBdryR L (edgeTest L φ) := by
  have key : ∀ (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ), |t| = L / 2 →
      edgeTest L φ (boxPoint b3 j t y) = 0 := by
    intro j t y ht
    by_contra hne
    have hmem := h.tsupport_edgeTest hφ (subset_tsupport _ hne)
    have hin : (boxPoint b3 j t y) j = t := by
      have := boxCoordEquiv_inner b3 (j.insertNth t y) j
      rw [Fin.insertNth_apply_same, inner_b3] at this
      exact this
    have htop : ∀ j' : Fin 3, (j' = 0 ∨ j' = 1) → j' = j → t = L / 2 := by
      intro j' hj' hjj
      subst hjj
      have hlow := h.lower_lt hmem hj'
      rw [hin] at hlow
      rcases abs_eq (by positivity : (0 : ℝ) ≤ L / 2) |>.1 ht with h' | h'
      · exact h'
      · exfalso; rw [h'] at hlow; linarith
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with hj | hj | hj
    · subst hj
      exact hne (edgeTest_of_eq0 (by rw [hin, htop 0 (Or.inl rfl) rfl]))
    · subst hj
      exact hne (edgeTest_of_eq1 (by rw [hin, htop 1 (Or.inr rfl) rfl]))
    · subst hj
      have := h.coord2_lt hmem
      rw [hin, ht] at this
      exact lt_irrefl _ this
  intro j y _
  refine ⟨key j _ y ?_, key j _ y ?_⟩
  · rw [abs_div, abs_of_pos hL]; norm_num
  · rw [abs_div, abs_neg, abs_of_pos hL]; norm_num

theorem laplacian_edgeTest {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (x : R3) :
    Δ (edgeTest L φ) x =
      Δ φ x - Δ φ (ρ0 L x) - Δ φ (ρ1 L x) + Δ φ (ρ0 L (ρ1 L x)) := by
  have c0 : ContDiff ℝ 2 (fun y => φ (ρ0 L y)) := hφ.comp (contDiff_coordReflect _ _)
  have c1 : ContDiff ℝ 2 (fun y => φ (ρ1 L y)) := hφ.comp (contDiff_coordReflect _ _)
  have c01 : ContDiff ℝ 2 (fun y => φ (ρ0 L (ρ1 L y))) :=
    hφ.comp ((contDiff_coordReflect _ _).comp (contDiff_coordReflect _ _))
  have e : edgeTest L φ = (fun x => φ x - φ (ρ0 L x) - φ (ρ1 L x)) +
      fun y => φ (ρ0 L (ρ1 L y)) := rfl
  have e1 : (fun x => φ x - φ (ρ0 L x) - φ (ρ1 L x)) =
      (fun x => φ x - φ (ρ0 L x)) - fun x => φ (ρ1 L x) := rfl
  have e2 : (fun x => φ x - φ (ρ0 L x)) = φ - fun x => φ (ρ0 L x) := rfl
  have d2 : ContDiff ℝ 2 (fun x => φ x - φ (ρ0 L x)) := hφ.sub c0
  have d1 : ContDiff ℝ 2 (fun x => φ x - φ (ρ0 L x) - φ (ρ1 L x)) := d2.sub c1
  rw [e, ContDiffAt.laplacian_add d1.contDiffAt c01.contDiffAt, e1,
    ContDiffAt.laplacian_sub d2.contDiffAt c1.contDiffAt, e2,
    ContDiffAt.laplacian_sub hφ.contDiffAt c0.contDiffAt]
  have l0 := laplacian_comp_coordReflect (0 : Fin 3) (L / 2) hφ x
  have l1 := laplacian_comp_coordReflect (1 : Fin 3) (L / 2) hφ x
  have l01 : Δ (fun y => φ (ρ0 L (ρ1 L y))) x = Δ φ (ρ0 L (ρ1 L x)) := by
    have := laplacian_comp_coordReflect (1 : Fin 3) (L / 2) c0 x
    rw [this, laplacian_comp_coordReflect (0 : Fin 3) (L / 2) hφ]
  simp only [l0, l1, l01]

/-- The double odd reflection of `u` across the two faces through the edge. -/
def edgeRefl (L : ℝ) (u : R3 → ℝ) (x : R3) : ℝ :=
  oddRefl 1 (L / 2) (oddRefl 0 (L / 2) u) x

theorem oddRefl_def (k : Fin 3) (c : ℝ) (g : R3 → ℝ) (x : R3) :
    oddRefl k c g x = (lowerHalf k c).indicator g x -
      (lowerHalf k c).indicator g (coordReflect k c x) := rfl

theorem edgeRefl_eq (u : R3 → ℝ) (x : R3) :
    edgeRefl L u x =
      (lowerHalf 1 (L / 2)).indicator ((lowerHalf 0 (L / 2)).indicator u) x -
      (lowerHalf 1 (L / 2)).indicator ((lowerHalf 0 (L / 2)).indicator u) (ρ0 L x) -
      (lowerHalf 1 (L / 2)).indicator ((lowerHalf 0 (L / 2)).indicator u) (ρ1 L x) +
      (lowerHalf 1 (L / 2)).indicator ((lowerHalf 0 (L / 2)).indicator u) (ρ0 L (ρ1 L x)) := by
  set V := (lowerHalf 1 (L / 2)).indicator ((lowerHalf 0 (L / 2)).indicator u) with hV
  have hH1 : ∀ z : R3, ρ0 L z ∈ lowerHalf 1 (L / 2) ↔ z ∈ lowerHalf 1 (L / 2) := fun z => by
    simp only [lowerHalf, mem_ofPred_eq]
    rw [coordReflect_apply_ne (show (1 : Fin 3) ≠ 0 by decide)]
  have hstep : ∀ z : R3, (lowerHalf 1 (L / 2)).indicator (oddRefl 0 (L / 2) u) z =
      V z - V (ρ0 L z) := fun z => by
    by_cases hz : z ∈ lowerHalf 1 (L / 2)
    · simp only [V, indicator_of_mem hz, indicator_of_mem ((hH1 z).2 hz), oddRefl]
    · simp only [V, indicator_of_notMem hz, indicator_of_notMem (fun h' => hz ((hH1 z).1 h')),
        sub_zero]
  rw [edgeRefl, oddRefl_def, hstep, hstep]
  ring

include hL in
/-- **Weyl's lemma at a right-angle edge.** `w ∈ H¹₀(Q_L)`, weakly harmonic against test
functions supported in `B(p, r)` that vanish on `∂Q_L`, where `p` lies on the edge
`{x₀ = x₁ = L/2}` and the ball meets no other face. Then the double odd reflection of `w` agrees
a.e. on `B(p, r/2)` with a smooth function that is harmonic there. -/
theorem exists_smooth_harmonic_rep_edge_ball {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (h : EdgeBall L p r)
    (hharm : ∀ ψ : R3 → ℝ, ∀ hψ : ContDiff ℝ ∞ ψ, tsupport ψ ⊆ ball p r →
      VanishesBoxBdryR L ψ →
        h1AnisoBilin L (fun _ => 1) w (embH1 L hL ψ (contDiff_one_of_top hψ)) = 0) :
    ∃ U : R3 → ℝ, ContDiff ℝ ∞ U ∧ (∀ x ∈ ball p (r / 2), Δ U x = 0) ∧
      ∀ᵐ x ∂(volume.restrict (ball p (r / 2))), U x = edgeRefl L (val0 w) x := by
  set u := val0 w with hudef
  set T := (boxSetND b3 L).indicator u with hTdef
  have hT : Integrable T :=
    (integrable_indicator_iff (measurableSet_boxSetND b3 L)).2 (integrable_component w 0)
  have hVT : ∀ x ∈ ball p r,
      (lowerHalf 1 (L / 2)).indicator ((lowerHalf 0 (L / 2)).indicator u) x = T x := fun x hx => by
    have hb := h.mem_box_iff hx
    by_cases h1 : x ∈ lowerHalf 1 (L / 2)
    · by_cases h0 : x ∈ lowerHalf 0 (L / 2)
      · simp only [T, indicator_of_mem h1, indicator_of_mem h0, indicator_of_mem (hb.2 ⟨h0, h1⟩)]
      · simp only [T, indicator_of_mem h1, indicator_of_notMem h0,
          indicator_of_notMem (fun h' => h0 (hb.1 h').1)]
    · simp only [T, indicator_of_notMem h1, indicator_of_notMem (fun h' => h1 (hb.1 h').2)]
  have hrefl_eq : ∀ x ∈ ball p r,
      edgeRefl L u x = T x - T (ρ0 L x) - T (ρ1 L x) + T (ρ0 L (ρ1 L x)) := fun x hx => by
    rw [edgeRefl_eq, hVT x hx, hVT _ (h.mem0 hx), hVT _ (h.mem1 hx),
      hVT _ (h.mem0 (h.mem1 hx))]
  -- change of variables for the reflections
  have hcv : ∀ (k : Fin 3) (f : R3 → ℝ),
      ∫ x, T (coordReflect k (L / 2) x) * f x = ∫ x, T x * f (coordReflect k (L / 2) x) := by
    intro k f
    rw [← integral_comp_coordReflect k (L / 2) (fun x => T x * f (coordReflect k (L / 2) x))]
    simp only [coordReflect_coordReflect]
  have hweak : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball p r →
      ∫ y in ball p r, edgeRefl L u y * Δ φ y = 0 := by
    intro φ hφ hsupp
    have hφ2 : ContDiff ℝ 2 φ := contDiff_two_of_top' hφ
    have hΔs : tsupport (Δ φ) ⊆ ball p r := (tsupport_laplacian_subset φ).trans hsupp
    have hΔc : HasCompactSupport (Δ φ) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p r)
        ((subset_tsupport _).trans (hΔs.trans ball_subset_closedBall))
    have hΔcont : Continuous (Δ φ) := continuous_laplacian_real hφ2
    obtain ⟨C, hC⟩ := hΔcont.bounded_above_of_compact_support hΔc
    have hint : ∀ g : R3 → R3, Continuous g → Integrable (fun x => T x * Δ φ (g x)) :=
      fun g hg => hT.mul_bdd (hΔcont.comp hg).aestronglyMeasurable (ae_of_all _ fun x => hC _)
    have hint' : ∀ (k : Fin 3) (g : R3 → R3), Continuous g →
        Integrable (fun x => T (coordReflect k (L / 2) x) * Δ φ (g x)) := by
      intro k g hg
      have := (measurePreserving_coordReflect k (L / 2)).integrable_comp_emb
        (coordReflectEquiv k (L / 2)).measurableEmbedding |>.2
        (hint (fun x => g (coordReflect k (L / 2) x)) (hg.comp (continuous_coordReflect _ _)))
      simpa [Function.comp_def, coordReflect_coordReflect] using this
    have c0 := continuous_coordReflect (0 : Fin 3) (L / 2)
    have c1 := continuous_coordReflect (1 : Fin 3) (L / 2)
    have hψ := contDiff_edgeTest (L := L) hφ
    have hψs := h.tsupport_edgeTest hsupp
    have hψc : HasCompactSupport (edgeTest L φ) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p r)
        ((subset_tsupport _).trans (hψs.trans ball_subset_closedBall))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [laplacian_eq_zero_of_notMem_tsupport (φ := φ) (fun h' => hx (hsupp h')), mul_zero]]
    have hpt : (fun x => edgeRefl L u x * Δ φ x) = fun x =>
        T x * Δ φ x - T (ρ0 L x) * Δ φ x - T (ρ1 L x) * Δ φ x +
          T (ρ0 L (ρ1 L x)) * Δ φ x := funext fun x => by
      by_cases hx : x ∈ ball p r
      · rw [hrefl_eq x hx]; ring
      · rw [laplacian_eq_zero_of_notMem_tsupport (φ := φ) (fun h' => hx (hsupp h'))]; ring
    -- the doubly reflected term, by two changes of variables
    set P0 := coordReflect (0 : Fin 3) (L / 2) with hP0
    set P1 := coordReflect (1 : Fin 3) (L / 2) with hP1
    have h01 : ∫ x, T (P0 (P1 x)) * Δ φ x = ∫ x, T x * Δ φ (P0 (P1 x)) := by
      rw [← integral_comp_coordReflect 1 (L / 2)]
      simp only [hP1, coordReflect_coordReflect]
      rw [hcv 0 (fun x => Δ φ (coordReflect 1 (L / 2) x))]
      congr 1; funext x
      rw [coordReflect_comm (show (1 : Fin 3) ≠ 0 by decide)]
    have iA : Integrable (fun x => T x * Δ φ x) := by simpa using hint id continuous_id
    have iB : Integrable (fun x => T (P0 x) * Δ φ x) := by simpa using hint' 0 id continuous_id
    have iC : Integrable (fun x => T (P1 x) * Δ φ x) := by simpa using hint' 1 id continuous_id
    have iD : Integrable (fun x => T (P0 (P1 x)) * Δ φ x) := by
      have := (measurePreserving_coordReflect (1 : Fin 3) (L / 2)).integrable_comp_emb
        (coordReflectEquiv 1 (L / 2)).measurableEmbedding |>.2
        (hint' 0 (fun x => coordReflect 1 (L / 2) x) c1)
      simpa [Function.comp_def, coordReflect_coordReflect] using this
    have jB : Integrable (fun x => T x * Δ φ (P0 x)) := hint _ c0
    have jC : Integrable (fun x => T x * Δ φ (P1 x)) := hint _ c1
    have jD : Integrable (fun x => T x * Δ φ (P0 (P1 x))) := hint _ (c0.comp c1)
    rw [hpt]
    simp only [ρ0, ρ1, ← hP0, ← hP1]
    rw [integral_add (f := fun x => T x * Δ φ x - T (P0 x) * Δ φ x - T (P1 x) * Δ φ x)
        ((iA.sub iB).sub iC) iD,
      integral_sub (f := fun x => T x * Δ φ x - T (P0 x) * Δ φ x) (iA.sub iB) iC,
      integral_sub iA iB, hcv 0 (Δ φ), hcv 1 (Δ φ), h01, ← integral_sub iA jB,
      ← integral_sub (f := fun x => T x * Δ φ x - T x * Δ φ (P0 x)) (iA.sub jB) jC,
      ← integral_add (f := fun x => T x * Δ φ x - T x * Δ φ (P0 x) - T x * Δ φ (P1 x))
        ((iA.sub jB).sub jC) jD]
    have hfin : (fun x => T x * Δ φ x - T x * Δ φ (P0 x) - T x * Δ φ (P1 x) +
        T x * Δ φ (P0 (P1 x))) =
        (boxSetND b3 L).indicator (fun x => u x * Δ (edgeTest L φ) x) := funext fun x => by
      by_cases hx : x ∈ boxSetND b3 L
      · rw [indicator_of_mem hx, hTdef, indicator_of_mem hx, laplacian_edgeTest hφ2]; ring
      · rw [indicator_of_notMem hx, hTdef, indicator_of_notMem hx]; ring
    rw [hfin, integral_indicator (measurableSet_boxSetND b3 L),
      integral_box_mul_laplacian_eq_neg_bilin hL hw hψ hψc,
      hharm _ hψ hψs (h.vanishesBoxBdryR_edgeTest hL hsupp), neg_zero]
  have hint_odd : IntegrableOn (edgeRefl L u) (ball p r) := by
    have hb : ∀ (g : R3 → R3), Continuous g → (∀ x ∈ ball p r, g x ∈ ball p r) →
        MeasurePreserving g volume volume → MeasurableEmbedding g →
        IntegrableOn (fun x => T (g x)) (ball p r) := by
      intro g _ hgb hg hge
      have := (hg.integrableOn_comp_preimage hge (s := ball p r)).2 hT.integrableOn
      exact this.mono_set fun x hx => hgb x hx
    have i0 := hb (ρ0 L) (continuous_coordReflect _ _) (fun x hx => h.mem0 hx)
      (measurePreserving_coordReflect _ _) (coordReflectEquiv 0 (L / 2)).measurableEmbedding
    have i1 := hb (ρ1 L) (continuous_coordReflect _ _) (fun x hx => h.mem1 hx)
      (measurePreserving_coordReflect _ _) (coordReflectEquiv 1 (L / 2)).measurableEmbedding
    have i01 := hb (fun x => ρ0 L (ρ1 L x))
      ((continuous_coordReflect _ _).comp (continuous_coordReflect _ _))
      (fun x hx => h.mem0 (h.mem1 hx))
      ((measurePreserving_coordReflect _ _).comp (measurePreserving_coordReflect _ _))
      ((coordReflectEquiv 0 (L / 2)).measurableEmbedding.comp
        (coordReflectEquiv 1 (L / 2)).measurableEmbedding)
    exact (((hT.integrableOn.sub i0).sub i1).add i01).congr_fun
      (fun x hx => (hrefl_eq x hx).symm) measurableSet_ball
  exact exists_smooth_harmonic_rep_ball_of_weak h.pos hint_odd hweak

end Edge

end MathlibExt.Analysis.Scattering.FaceReflectionWeyl3D
