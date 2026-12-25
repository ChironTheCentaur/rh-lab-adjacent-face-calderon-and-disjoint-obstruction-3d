/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FaceReflectionWeyl3D

/-!
# A harmonic representative of the odd reflection on a whole region (SS4a)

Rung SS4a of the separate-patch stability plan (`ah106a-adjface/sep-stab/ss4/STATUS_SS4.md`).
`exists_smooth_harmonic_rep_face_ball` gives a harmonic representative of the odd reflection of
`w ∈ H¹₀(Q_L)` across a face only on the half ball `B(p, r/2)` of a ball meeting no other face.
The cone chain of rung SS4 needs one function, harmonic on balls of radius `4s/5` at depth `s`
below the next face, which no single face ball contains. Here the local representatives are glued.

* `exists_glued_harmonic`: local smooth harmonic functions, each a.e. equal to one function `F` on
  its ball, glue to one `W`, smooth and harmonic on the union and a.e. equal to `F` there.
* **`exists_harmonic_oddRefl_rep`**: for `w ∈ H¹₀(Q_L)` weakly harmonic against tests supported in
  an open set `O`, symmetric under the reflection across `{x_k = L/2}`, lying above the opposite
  face and inside the other four, the odd reflection of `w` has a representative smooth and
  harmonic on all of `O`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Metric Set
open _root_.InnerProductSpace Laplacian
open scoped ContDiff RealInnerProductSpace Topology

namespace MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D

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
open MathlibExt.Analysis.Scattering.FaceReflectionWeyl3D

/-! ## Gluing -/

/-- **Gluing harmonic representatives.** If every point of the open set `O` has a ball in `O` on
which some smooth function, harmonic on the ball, equals `F` a.e., then one function `W` is smooth
and harmonic at every point of `O`, equals each local representative on its ball, and equals `F`
a.e. on `O`. -/
theorem exists_glued_harmonic {O : Set R3} {F : R3 → ℝ}
    (hloc : ∀ x ∈ O, ∃ r > 0, ball x r ⊆ O ∧ ∃ U : R3 → ℝ, ContDiff ℝ ∞ U ∧
      (∀ y ∈ ball x r, Δ U y = 0) ∧ ∀ᵐ y ∂(volume.restrict (ball x r)), U y = F y) :
    ∃ W : R3 → ℝ, (∀ x ∈ O, ContDiffAt ℝ ∞ W x) ∧ (∀ x ∈ O, Δ W x = 0) ∧
      ∀ᵐ y ∂(volume.restrict O), W y = F y := by
  classical
  choose r hr hrO U hU hΔ hae using hloc
  set W : R3 → ℝ := fun y => if h : y ∈ O then U y h y else 0 with hWdef
  -- `W` is the local representative on each ball
  have heq : ∀ x (hx : x ∈ O), EqOn W (U x hx) (ball x (r x hx)) := by
    intro x hx y hy
    have hyO : y ∈ O := hrO x hx hy
    simp only [hWdef, hyO, ↓reduceDIte]
    set V := ball y (r y hyO) ∩ ball x (r x hx) with hV
    have hVo : IsOpen V := isOpen_ball.inter isOpen_ball
    have hyV : y ∈ V := ⟨mem_ball_self (hr y hyO), hy⟩
    have h1 : ∀ᵐ z ∂(volume.restrict V), U y hyO z = F z :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae y hyO)
    have h2 : ∀ᵐ z ∂(volume.restrict V), U x hx z = F z :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae x hx)
    have h12 : U y hyO =ᵐ[volume.restrict V] U x hx := by
      filter_upwards [h1, h2] with z e1 e2 using e1.trans e2.symm
    exact Measure.eqOn_open_of_ae_eq h12 hVo (hU y hyO).continuous.continuousOn
      (hU x hx).continuous.continuousOn hyV
  have hev : ∀ x (hx : x ∈ O), W =ᶠ[𝓝 x] U x hx := fun x hx =>
    Filter.eventuallyEq_of_mem (ball_mem_nhds x (hr x hx)) (heq x hx)
  refine ⟨W, fun x hx => ((hU x hx).contDiffAt).congr_of_eventuallyEq (hev x hx),
    fun x hx => ?_, ?_⟩
  · rw [(laplacian_congr_nhds (hev x hx)).self_of_nhds]
    exact hΔ x hx x (mem_ball_self (hr x hx))
  · -- a countable subcover
    obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun i : O => ball (i : R3) (r i i.2)) fun i => isOpen_ball
    have hO : O = ⋃ i ∈ T, ball (i : R3) (r i i.2) := by
      rw [hTU]
      ext y
      simp only [mem_iUnion]
      exact ⟨fun hy => ⟨⟨y, hy⟩, mem_ball_self (hr y hy)⟩, fun ⟨i, hi⟩ => hrO i i.2 hi⟩
    rw [hO, ae_restrict_biUnion_iff _ hTc]
    intro i _
    filter_upwards [hae i i.2, ae_restrict_mem measurableSet_ball] with y hy hyb
    rw [heq i i.2 hyb, hy]

/-! ## Local representatives of the odd reflection -/

theorem boxPoint_apply_self (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) : (boxPoint b3 j t y) j = t := by
  have := boxCoordEquiv_inner b3 (j.insertNth t y) j
  rw [Fin.insertNth_apply_same, inner_b3] at this
  exact this

/-- A ball inside `{|y_j| < L/2}` has `|x_j| + r ≤ L/2`. -/
theorem abs_add_le_of_ball_subset {L : ℝ} {x : R3} {r : ℝ} {j : Fin 3}
    (h : ∀ y ∈ ball x r, |y j| < L / 2) (hr : 0 < r) : |x j| + r ≤ L / 2 := by
  by_contra hlt
  push Not at hlt
  have hx := h x (mem_ball_self hr)
  set t := L / 2 - |x j| with ht
  have ht0 : 0 < t := by linarith
  have htr : t < r := by linarith
  set s : ℝ := if 0 ≤ x j then 1 else -1 with hs
  have hs1 : |s| = 1 := by rw [hs]; split_ifs <;> simp
  set y : R3 := x + (s * t) • EuclideanSpace.single j (1 : ℝ) with hy
  have hyb : y ∈ ball x r := by
    rw [mem_ball, hy, dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single,
      norm_one, mul_one, Real.norm_eq_abs, abs_mul, hs1, one_mul, abs_of_pos ht0]
    exact htr
  have hyj : |y j| = L / 2 := by
    have : y j = x j + s * t := by simp [hy]
    rw [this, hs]
    split_ifs with h0
    · rw [one_mul, abs_of_nonneg (by linarith), ht, abs_of_nonneg h0]; ring
    · push Not at h0
      rw [neg_one_mul, show x j + -t = -(L / 2) by rw [ht, abs_of_neg h0]; ring, abs_neg,
        abs_of_pos (by linarith [abs_nonneg (x j)])]
  exact lt_irrefl _ (hyj ▸ h y hyb)

variable {L : ℝ} (hL : 0 < L)

/-- The region hypotheses: `O` open, symmetric under the reflection across `{x_k = L/2}`, inside
the four faces `{x_j = ±L/2}`, `j ≠ k`, and above the face `{x_k = -L/2}`. -/
structure ReflRegion (L : ℝ) (k : Fin 3) (O : Set R3) : Prop where
  isOpen : IsOpen O
  symm : ∀ x ∈ O, coordReflect k (L / 2) x ∈ O
  side : ∀ x ∈ O, ∀ j, j ≠ k → |x j| < L / 2
  lower : ∀ x ∈ O, -L / 2 < x k

include hL in
/-- Below the face: Weyl's lemma for `w` itself. -/
theorem exists_rep_lower {w : H1Box3 L} (hw : w ∈ H10Box3 L hL) {k : Fin 3} {O : Set R3}
    (hO : ReflRegion L k O)
    (hharm : ∀ ψ : R3 → ℝ, ∀ hψ : ContDiff ℝ ∞ ψ, tsupport ψ ⊆ O → VanishesBoxBdryR L ψ →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL ψ (contDiff_one_of_top hψ)) = 0)
    {x : R3} (hxO : x ∈ O) (hxk : x k < L / 2) :
    ∃ r > 0, ball x r ⊆ O ∧ ∃ U : R3 → ℝ, ContDiff ℝ ∞ U ∧ (∀ y ∈ ball x r, Δ U y = 0) ∧
      ∀ᵐ y ∂(volume.restrict (ball x r)), U y = oddRefl k (L / 2) (val0 w) y := by
  obtain ⟨r₀, hr₀, hr₀O⟩ := Metric.isOpen_iff.1 hO.isOpen x hxO
  set R := min r₀ (L / 2 - x k) with hR
  have hR0 : 0 < R := lt_min hr₀ (by linarith)
  have hRO : ball x R ⊆ O := (ball_subset_ball (min_le_left _ _)).trans hr₀O
  have hlow : ∀ y ∈ ball x R, y k < L / 2 := fun y hy => by
    have := (abs_sub_lt_iff.1 (abs_sub_lt_of_mem_ball' hy k)).1
    have : R ≤ L / 2 - x k := min_le_right _ _
    linarith
  have hbox : ball x R ⊆ boxSetND b3 L := fun y hy j => by
    rw [inner_b3]
    by_cases hj : j = k
    · subst hj; exact ⟨hO.lower y (hRO hy), (hlow y hy).le⟩
    · have := abs_lt.1 (hO.side y (hRO hy) j hj)
      exact ⟨by linarith [this.1], this.2.le⟩
  set u := val0 w with hu
  have hint : IntegrableOn u (ball x R) :=
    (show IntegrableOn u (boxSetND b3 L) volume from integrable_component w 0).mono_set hbox
  have hweak : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball x R →
      ∫ y in ball x R, u y * Δ φ y = 0 := by
    intro φ hφ hsupp
    have hφc : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x R)
        ((subset_tsupport _).trans (hsupp.trans ball_subset_closedBall))
    have hf0 : ∀ y ∉ ball x R, u y * Δ φ y = 0 := fun y hy => by
      rw [laplacian_eq_zero_of_notMem_tsupport (φ := φ) (fun h' => hy (hsupp h')), mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf0,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := boxSetND b3 L)
        (fun y hy => hf0 y fun hb => hy (hbox hb)),
      integral_box_mul_laplacian_eq_neg_bilin hL hw hφ hφc]
    have hvan : VanishesBoxBdryR L φ := by
      have key : ∀ (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ), |t| = L / 2 →
          φ (boxPoint b3 j t y) = 0 := by
        intro j t y ht
        refine image_eq_zero_of_notMem_tsupport fun hm => ?_
        have hb := hsupp hm
        have hin := boxPoint_apply_self j t y
        by_cases hj : j = k
        · subst hj
          have h1 := hlow _ hb
          have h2 := hO.lower _ (hRO hb)
          rw [hin] at h1 h2
          rcases abs_eq (by positivity : (0 : ℝ) ≤ L / 2) |>.1 ht with h' | h' <;>
            · rw [h'] at h1 h2; linarith
        · have := hO.side _ (hRO hb) j hj
          rw [hin, ht] at this
          exact lt_irrefl _ this
      intro j y _
      refine ⟨key j _ y ?_, key j _ y ?_⟩
      · rw [abs_div, abs_of_pos hL]; norm_num
      · rw [abs_div, abs_neg, abs_of_pos hL]; norm_num
    rw [hharm φ hφ (hsupp.trans hRO) hvan, neg_zero]
  obtain ⟨U, hU, hΔU, hUae⟩ := exists_smooth_harmonic_rep_ball_of_weak hR0 hint hweak
  refine ⟨R / 2, half_pos hR0, (ball_subset_ball (by linarith)).trans hRO, U, hU, hΔU, ?_⟩
  filter_upwards [hUae, ae_restrict_mem measurableSet_ball] with y hy hyb
  rw [hy, oddRefl_of_lt _ (hlow y (ball_subset_ball (by linarith) hyb))]

include hL in
/-- On the face: the face ball version of Weyl's lemma. -/
theorem exists_rep_face {w : H1Box3 L} (hw : w ∈ H10Box3 L hL) {k : Fin 3} {O : Set R3}
    (hO : ReflRegion L k O)
    (hharm : ∀ ψ : R3 → ℝ, ∀ hψ : ContDiff ℝ ∞ ψ, tsupport ψ ⊆ O → VanishesBoxBdryR L ψ →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL ψ (contDiff_one_of_top hψ)) = 0)
    {x : R3} (hxO : x ∈ O) (hxk : x k = L / 2) :
    ∃ r > 0, ball x r ⊆ O ∧ ∃ U : R3 → ℝ, ContDiff ℝ ∞ U ∧ (∀ y ∈ ball x r, Δ U y = 0) ∧
      ∀ᵐ y ∂(volume.restrict (ball x r)), U y = oddRefl k (L / 2) (val0 w) y := by
  obtain ⟨r₀, hr₀, hr₀O⟩ := Metric.isOpen_iff.1 hO.isOpen x hxO
  set R := min r₀ L with hR
  have hR0 : 0 < R := lt_min hr₀ hL
  have hRO : ball x R ⊆ O := (ball_subset_ball (min_le_left _ _)).trans hr₀O
  have hF : FaceBall L k x R := ⟨hR0, hxk, min_le_right _ _, fun j hj =>
    abs_add_le_of_ball_subset (fun y hy => hO.side y (hRO hy) j hj) hR0⟩
  obtain ⟨U, hU, hΔU, hUae⟩ := exists_smooth_harmonic_rep_face_ball hL hw hF
    fun ψ hψ hs hv => hharm ψ hψ (hs.trans hRO) hv
  exact ⟨R / 2, half_pos hR0, (ball_subset_ball (by linarith)).trans hRO, U, hU, hΔU, hUae⟩

include hL in
/-- Above the face: the reflected representative from below. -/
theorem exists_rep_upper {w : H1Box3 L} (hw : w ∈ H10Box3 L hL) {k : Fin 3} {O : Set R3}
    (hO : ReflRegion L k O)
    (hharm : ∀ ψ : R3 → ℝ, ∀ hψ : ContDiff ℝ ∞ ψ, tsupport ψ ⊆ O → VanishesBoxBdryR L ψ →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL ψ (contDiff_one_of_top hψ)) = 0)
    {x : R3} (hxO : x ∈ O) (hxk : L / 2 < x k) :
    ∃ r > 0, ball x r ⊆ O ∧ ∃ U : R3 → ℝ, ContDiff ℝ ∞ U ∧ (∀ y ∈ ball x r, Δ U y = 0) ∧
      ∀ᵐ y ∂(volume.restrict (ball x r)), U y = oddRefl k (L / 2) (val0 w) y := by
  set ρ := coordReflect k (L / 2) with hρ
  have hρx : ρ x k < L / 2 := by rw [hρ, coordReflect_apply_self]; linarith
  obtain ⟨R, hR0, hRO, U', hU', hΔU', hae'⟩ :=
    exists_rep_lower hL hw hO hharm (hO.symm x hxO) hρx
  have hpre : ρ ⁻¹' ball (ρ x) R = ball x R := by
    ext y; simp only [mem_preimage, mem_ball, hρ, dist_coordReflect]
  refine ⟨R, hR0, fun y hy => ?_, -(fun y => U' (ρ y)), (hU'.comp (contDiff_coordReflect k _)).neg,
    fun y hy => ?_, ?_⟩
  · have : ρ y ∈ ball (ρ x) R := by rw [← hpre] at hy; exact hy
    have h := hO.symm _ (hRO this)
    rwa [hρ, coordReflect_coordReflect] at h
  · rw [laplacian_neg, Pi.neg_apply,
      laplacian_comp_coordReflect k _ (hU'.of_le (by simp)),
      hΔU' _ (by rw [mem_ball, dist_coordReflect]; exact hy),
      neg_zero]
  · have hmp := (measurePreserving_coordReflect k (L / 2)).restrict_preimage
      (measurableSet_ball (x := ρ x) (ε := R))
    rw [hpre] at hmp
    filter_upwards [hmp.quasiMeasurePreserving.ae hae'] with y hy
    simp only [Pi.neg_apply]
    rw [hy, oddRefl_comp, neg_neg]

include hL in
/-- **A harmonic representative of the odd reflection on a region.** `w ∈ H¹₀(Q_L)` weakly
harmonic against the tests supported in `O` (a region symmetric under the reflection across
`{x_k = L/2}`, above the face `{x_k = -L/2}` and inside the other four faces) that vanish on `∂Q_L`.
Then one function `W` is smooth and harmonic at every point of `O` and equals the odd reflection
of `w` a.e. on `O`. -/
theorem exists_harmonic_oddRefl_rep {w : H1Box3 L} (hw : w ∈ H10Box3 L hL) {k : Fin 3}
    {O : Set R3} (hO : ReflRegion L k O)
    (hharm : ∀ ψ : R3 → ℝ, ∀ hψ : ContDiff ℝ ∞ ψ, tsupport ψ ⊆ O → VanishesBoxBdryR L ψ →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL ψ (contDiff_one_of_top hψ)) = 0) :
    ∃ W : R3 → ℝ, (∀ x ∈ O, ContDiffAt ℝ ∞ W x) ∧ (∀ x ∈ O, Δ W x = 0) ∧
      ∀ᵐ y ∂(volume.restrict O), W y = oddRefl k (L / 2) (val0 w) y := by
  refine exists_glued_harmonic fun x hxO => ?_
  rcases lt_trichotomy (x k) (L / 2) with h | h | h
  · exact exists_rep_lower hL hw hO hharm hxO h
  · exact exists_rep_face hL hw hO hharm hxO h
  · exact exists_rep_upper hL hw hO hharm hxO h

end MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D
