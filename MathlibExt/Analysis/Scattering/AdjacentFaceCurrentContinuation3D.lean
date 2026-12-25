/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AdjacentFaceCurrent3D

/-!
# The face current of an adjacent-face datum, globalized along the output face (AH106a B3)

`LocalCurrent … g p r` (defined in `AdjacentFaceCurrent3D`) says: on the ball `ball p r` around
a point of the output face `F_N = {x₀ = L/2}` there is a smooth harmonic `U`, vanishing on the
plane, with `⟨Λ_γ g, H⟩ = ∫_{F_N} H · (a + l·x) ∂₀U` for every smooth `H` supported in the ball.
(Rung B2, `AdjacentFaceLocalCurrent3D.localCurrent_of_layer`, proves it at every point of the open
face.) This file shows that local currents fit
together into one function on the open face, that two of them which agree on a tiny patch agree
on the whole open face (`face_continuation`), and that the pairings then agree on the step-A
output tests.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AdjacentFaceCurrentContinuation3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff RealInnerProductSpace
open _root_.InnerProductSpace Laplacian
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D
open MathlibExt.Analysis.Scattering.CoreEnergyDuality3D
open MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D
open MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D
open MathlibExt.Analysis.PDE.SchrodingerCarleman3D
open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D
open MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D
open MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D (faceIso)
open MathlibExt.Analysis.Scattering.AdjacentFaceCurrent3D (LocalCurrent)

variable {L c C : ℝ} {γ : R3 → ℝ}

/-! ## Points of the output face -/

theorem bp_apply0 (L : ℝ) (y : Fin 2 → ℝ) : boxPoint b3 0 (L / 2) y 0 = L / 2 := by
  rw [SameFaceAffineLayerGauge3D.boxPoint_b3_coord]; rfl

theorem bp_apply1 (L : ℝ) (y : Fin 2 → ℝ) : boxPoint b3 0 (L / 2) y 1 = y 0 := by
  rw [SameFaceAffineLayerGauge3D.boxPoint_b3_coord]; rfl

theorem bp_apply2 (L : ℝ) (y : Fin 2 → ℝ) : boxPoint b3 0 (L / 2) y 2 = y 1 := by
  rw [SameFaceAffineLayerGauge3D.boxPoint_b3_coord]; rfl

theorem bp_eq_of_mem_plane {x : R3} (hx : x 0 = L / 2) :
    boxPoint b3 0 (L / 2) ![x 1, x 2] = x := by
  ext k
  fin_cases k
  · simp [bp_apply0, hx]
  · simp [bp_apply1]
  · simp [bp_apply2]

theorem abs_sub_le_dist_bp (y : Fin 2 → ℝ) (x : R3) :
    |y 0 - x 1| ≤ dist (boxPoint b3 0 (L / 2) y) x ∧ |y 1 - x 2| ≤ dist (boxPoint b3 0 (L / 2)
        y) x := by
  have h1 := abs_coord_sub_le_dist (boxPoint b3 0 (L / 2) y) x 1
  have h2 := abs_coord_sub_le_dist (boxPoint b3 0 (L / 2) y) x 2
  rw [bp_apply1] at h1
  rw [bp_apply2] at h2
  exact ⟨h1, h2⟩

/-- The open output face `F_N° = {x₀ = L/2, |x₁|, |x₂| < L/2}`. -/
abbrev faceN (L : ℝ) : Set R3 := facePiece 0 (L / 2) (L / 2)

theorem mem_faceN {x : R3} : x ∈ faceN L ↔ x 0 = L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2 := by
  simp only [faceN, facePiece, mem_ofPred_eq, mem_Ioo, abs_lt]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, h 1 (by decide), h 2 (by decide)⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · exact h1
    · exact h2

theorem integrableOn_boxCube_bp {F : R3 → ℝ} (hF : Continuous F) :
    IntegrableOn (fun y => F (boxPoint b3 0 (L / 2) y)) (boxCube 2 L) := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin 2 => Icc (-L / 2) (L / 2)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine ((hF.comp (continuous_boxPoint b3 0 (L / 2))).continuousOn.integrableOn_compact
      hK).mono_set
    ?_
  intro y hy
  simp only [boxCube, mem_univ_pi, mem_Ioc] at hy
  simp only [mem_univ_pi, mem_Icc]
  exact fun i => ⟨(hy i).1.le, (hy i).2⟩

/-- **Fundamental lemma on the face.** A continuous `f` whose face integrals against every smooth
`H` supported in `ball x δ` vanish is zero at the face point `x`. -/
theorem face_eq_zero_of_integral {f : R3 → ℝ} (hf : Continuous f) {x : R3} (hx : x ∈ faceN L)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ H : R3 → ℝ, ContDiff ℝ ∞ H → tsupport H ⊆ ball x δ →
      ∫ y in boxCube 2 L, H (boxPoint b3 0 (L / 2) y) * f (boxPoint b3 0 (L / 2) y) = 0) :
    f x = 0 := by
  by_contra hne
  obtain ⟨hx0, hx1, hx2⟩ := mem_faceN.1 hx
  have hpos : 0 < f x * f x := mul_self_pos.2 hne
  have hev : ∀ᶠ w in 𝓝 x, 0 < f x * f w :=
    ((continuous_const.mul hf).continuousAt (x := x)).eventually (lt_mem_nhds hpos)
  obtain ⟨ρ₀, hρ₀, hρ₀f⟩ := Metric.eventually_nhds_iff.1 hev
  set m := L / 2 - max |x 1| |x 2| with hm
  have hm0 : 0 < m := by have := max_lt hx1 hx2; linarith
  set ρ := min (min (δ / 2) (m / 2)) (ρ₀ / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hρδ : ρ < δ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hρm : ρ ≤ m / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρρ : ρ < ρ₀ := (min_le_right _ _).trans_lt (by linarith)
  let b : ContDiffBump x := ⟨ρ / 2, ρ, half_pos hρ0, half_lt_self hρ0⟩
  have hb := h (fun w => f x * b w) (contDiff_const.mul b.contDiff) (by
    refine (tsupport_mul_subset_right).trans ?_
    rw [b.tsupport_eq]
    exact closedBall_subset_ball hρδ)
  set G : (Fin 2 → ℝ) → ℝ := fun y =>
    b (boxPoint b3 0 (L / 2) y) * (f x * f (boxPoint b3 0 (L / 2) y)) with hG
  have hbG : ∀ y, b (boxPoint b3 0 (L / 2) y) ≠ 0 → |y 0 - x 1| < ρ ∧ |y 1 - x 2| < ρ := by
    intro y hy
    have : boxPoint b3 0 (L / 2) y ∈ ball x ρ := by
      rw [← b.support_eq]; exact hy
    have hd := abs_sub_le_dist_bp (L := L) y x
    rw [mem_ball] at this
    exact ⟨hd.1.trans_lt this, hd.2.trans_lt this⟩
  have hGnn : 0 ≤ G := by
    intro y
    by_cases hy : b (boxPoint b3 0 (L / 2) y) = 0
    · simp [hG, hy]
    · have hd : boxPoint b3 0 (L / 2) y ∈ ball x ρ := by rw [← b.support_eq]; exact hy
      have h' : 0 < f x * f (boxPoint b3 0 (L / 2) y) :=
        hρ₀f (lt_of_lt_of_le (mem_ball.1 hd) hρρ.le)
      exact mul_nonneg b.nonneg h'.le
  have hcont : Continuous G :=
    ((b.contDiff (n := 0)).continuous.comp (continuous_boxPoint b3 0 (L / 2))).mul
      (continuous_const.mul (hf.comp (continuous_boxPoint b3 0 (L / 2))))
  have hcomp : HasCompactSupport G := by
    refine HasCompactSupport.intro (K := Set.univ.pi fun i : Fin 2 => Icc (x i.succ - ρ) (x i.succ
        + ρ))
      (isCompact_univ_pi fun _ => isCompact_Icc) fun y hy => ?_
    by_contra hGy
    have hb0 : b (boxPoint b3 0 (L / 2) y) ≠ 0 := fun h0 => hGy (by simp [hG, h0])
    obtain ⟨h0, h1⟩ := hbG y hb0
    refine hy (fun i _ => ?_)
    rw [abs_lt] at h0 h1
    fin_cases i
    · exact ⟨by simp; linarith, by simp; linarith⟩
    · exact ⟨by simp; linarith, by simp; linarith⟩
  have hy0 : G ![x 1, x 2] ≠ 0 := by
    simp only [hG, bp_eq_of_mem_plane hx0]
    rw [b.one_of_mem_closedBall (mem_closedBall_self (half_pos hρ0).le), one_mul]
    exact hpos.ne'
  have hint := hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := volume) hcomp hGnn hy0
  have hset : ∫ y in boxCube 2 L, G y = ∫ y, G y := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    by_contra hGy
    have hb0 : b (boxPoint b3 0 (L / 2) y) ≠ 0 := fun h0 => hGy (by simp [hG, h0])
    obtain ⟨h0, h1⟩ := hbG y hb0
    refine hy (fun i _ => ?_)
    have ha1 := le_max_left |x 1| |x 2|
    have ha2 := le_max_right |x 1| |x 2|
    rw [abs_lt] at h0 h1 hx1 hx2
    rw [abs_le] at ha1 ha2
    fin_cases i
    · exact ⟨by simp; linarith [ha1.1], by simp; linarith [ha1.2]⟩
    · exact ⟨by simp; linarith [ha2.1], by simp; linarith [ha2.2]⟩
  have : ∫ y in boxCube 2 L, G y = 0 := by
    rw [← hb]
    refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
    simp only [hG]; ring
  linarith

/-! ## Witnesses of a local current agree on overlaps -/

section Witness

variable (hL : 0 < L) (hc : 0 < c) (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C)
  (a : ℝ) (l : Fin 3 → ℝ) (g : R3 → ℝ) (hg : ContDiff ℝ ∞ g)

/-- The body of `LocalCurrent` for a given harmonic function `U`. -/
def CurrentWitness (U : R3 → ℝ) (p : R3) (r : ℝ) : Prop :=
  ContDiff ℝ ∞ U ∧ (∀ x ∈ ball p r, Δ U x = 0) ∧ (∀ x ∈ ball p r, x 0 = L / 2 → U x = 0) ∧
    ∀ H : R3 → ℝ, ∀ hH : ContDiff ℝ ∞ H, tsupport H ⊆ ball p r →
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
          (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH)) =
        ∫ y in boxCube 2 L, H (boxPoint b3 0 (L / 2) y) *
          (affineFn a l (boxPoint b3 0 (L / 2) y) * pd U 0 (boxPoint b3 0 (L / 2) y))

theorem localCurrent_iff {p : R3} {r : ℝ} :
    LocalCurrent hL hc hγ hb a l g hg p r ↔ ∃ U, CurrentWitness hL hc hγ hb a l g hg U p r :=
  Iff.rfl

variable {hL hc hγ hb a l g hg}

theorem _root_.MathlibExt.Analysis.Scattering.AdjacentFaceCurrent3D.LocalCurrent.witness {p :
    R3} {r : ℝ} (h : LocalCurrent hL hc hγ hb a l g hg p r) :
    ∃ U, CurrentWitness hL hc hγ hb a l g hg U p r := h

theorem CurrentWitness.mono {U : R3 → ℝ} {p : R3} {r r' : ℝ}
    (h : CurrentWitness hL hc hγ hb a l g hg U p r) (hr : r' ≤ r) :
    CurrentWitness hL hc hγ hb a l g hg U p r' :=
  ⟨h.1, fun x hx => h.2.1 x (ball_subset_ball hr hx),
    fun x hx => h.2.2.1 x (ball_subset_ball hr hx),
    fun H hH hs => h.2.2.2 H hH (hs.trans (ball_subset_ball hr))⟩

theorem _root_.MathlibExt.Analysis.Scattering.AdjacentFaceCurrent3D.LocalCurrent.mono {p :
    R3} {r r' : ℝ} (h : LocalCurrent hL hc hγ hb a l g hg p r)
    (hr : r' ≤ r) : LocalCurrent hL hc hγ hb a l g hg p r' :=
  let ⟨U, hU⟩ := h; ⟨U, CurrentWitness.mono (hγ := hγ) (hb := hb) (hg := hg) hU hr⟩

theorem continuous_current {U : R3 → ℝ} (hU : ContDiff ℝ ∞ U) :
    Continuous fun x => affineFn a l x * pd U 0 x :=
  (contDiff_aff a l).continuous.mul (contDiff_pd_top hU 0).continuous

theorem integral_face_sub {H F₁ F₂ : R3 → ℝ} (hH : Continuous H) (h₁ : Continuous F₁)
    (h₂ : Continuous F₂) :
    (∫ y in boxCube 2 L, H (boxPoint b3 0 (L / 2) y) * F₁ (boxPoint b3 0 (L / 2) y)) -
        ∫ y in boxCube 2 L, H (boxPoint b3 0 (L / 2) y) * F₂ (boxPoint b3 0 (L / 2) y) =
      ∫ y in boxCube 2 L, H (boxPoint b3 0 (L / 2) y) *
        (F₁ (boxPoint b3 0 (L / 2) y) - F₂ (boxPoint b3 0 (L / 2) y)) := by
  rw [← integral_sub (integrableOn_boxCube_bp (L := L) (F := fun x => H x * F₁ x) (hH.mul h₁))
    (integrableOn_boxCube_bp (L := L) (F := fun x => H x * F₂ x) (hH.mul h₂))]
  congr 1; ext y; ring

theorem exists_ball_subset_inter {p p' x : R3} {r r' : ℝ} (hx : x ∈ ball p r)
    (hx' : x ∈ ball p' r') : ∃ δ > 0, ball x δ ⊆ ball p r ∩ ball p' r' := by
  rw [mem_ball] at hx hx'
  refine ⟨min (r - dist x p) (r' - dist x p'), lt_min (by linarith) (by linarith), fun w hw => ?_⟩
  rw [mem_ball] at hw
  have h1 := min_le_left (r - dist x p) (r' - dist x p')
  have h2 := min_le_right (r - dist x p) (r' - dist x p')
  exact ⟨mem_ball.2 (by linarith [dist_triangle w x p]),
    mem_ball.2 (by linarith [dist_triangle w x p'])⟩

/-- **Two witnesses give the same current** at every face point of the overlap of their balls. -/
theorem CurrentWitness.current_eq {U U' : R3 → ℝ} {p p' : R3} {r r' : ℝ}
    (h : CurrentWitness hL hc hγ hb a l g hg U p r)
    (h' : CurrentWitness hL hc hγ hb a l g hg U' p' r') {x : R3} (hxF : x ∈ faceN L)
    (hx : x ∈ ball p r) (hx' : x ∈ ball p' r') :
    affineFn a l x * pd U 0 x = affineFn a l x * pd U' 0 x := by
  obtain ⟨δ, hδ, hsub⟩ := exists_ball_subset_inter hx hx'
  rw [← sub_eq_zero]
  refine face_eq_zero_of_integral (f := fun w => affineFn a l w * pd U 0 w - affineFn a l w * pd
      U' 0 w)
    ((continuous_current h.1).sub (continuous_current h'.1)) hxF hδ fun H hH hs => ?_
  rw [← integral_face_sub hH.continuous (continuous_current h.1) (continuous_current h'.1),
    ← h.2.2.2 H hH (hs.trans (hsub.trans inter_subset_left)),
    ← h'.2.2.2 H hH (hs.trans (hsub.trans inter_subset_right)), sub_self]

end Witness

/-! ## The global current on the open face, and its continuation -/

section Global

variable {hL : 0 < L} {hc : 0 < c} {hγ : Continuous γ} {hb : ∀ x, c ≤ γ x ∧ γ x ≤ C}
  {a : ℝ} {l : Fin 3 → ℝ} {g : R3 → ℝ} {hg : ContDiff ℝ ∞ g}

open Classical in
/-- The current `(a + l·x) ∂₀U` on the open face, read off from the chosen local witness at each
point (well defined by `CurrentWitness.current_eq`). -/
def curOf (hloc : ∀ p ∈ faceN L, ∃ r > 0, LocalCurrent hL hc hγ hb a l g hg p r) (x : R3) : ℝ :=
  if hx : x ∈ faceN L then
    affineFn a l x * pd (Classical.choose (Classical.choose_spec (hloc x hx)).2) 0 x
  else 0

theorem curOf_eq (hloc : ∀ p ∈ faceN L, ∃ r > 0, LocalCurrent hL hc hγ hb a l g hg p r)
    {U : R3 → ℝ} {p : R3} {r : ℝ} (hU : CurrentWitness hL hc hγ hb a l g hg U p r) {x : R3}
    (hxF : x ∈ faceN L) (hx : x ∈ ball p r) : curOf hloc x = affineFn a l x * pd U 0 x := by
  unfold curOf
  simp only [hxF, ↓reduceDIte]
  have hspec := Classical.choose_spec (hloc x hxF)
  exact CurrentWitness.current_eq (Classical.choose_spec hspec.2.witness) hU hxF (mem_ball_self
      hspec.1) hx

end Global

section Two

variable {hL : 0 < L} {hc : 0 < c} {γ₁ γ₂ : R3 → ℝ} {hγ₁ : Continuous γ₁} {hγ₂ : Continuous γ₂}
  {hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C} {hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C}
  {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ} {g : R3 → ℝ} {hg : ContDiff ℝ ∞ g}

/-- **Continuation of the current.** If both conductivities have local currents at every point of
the open output face and their pairings agree on tests supported in a ball around one face point
`q`, then the two currents agree on the whole open face. -/
theorem curOf_eq_curOf
    (hloc₁ : ∀ p ∈ faceN L, ∃ r > 0, LocalCurrent hL hc hγ₁ hb₁ a₁ l₁ g hg p r)
    (hloc₂ : ∀ p ∈ faceN L, ∃ r > 0, LocalCurrent hL hc hγ₂ hb₂ a₂ l₂ g hg p r)
    {q : R3} (hq : q ∈ faceN L) {ε : ℝ} (hε : 0 < ε)
    (hdata : ∀ H : R3 → ℝ, ∀ hH : ContDiff ℝ ∞ H, tsupport H ⊆ ball q ε →
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
          (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH)) =
        weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
          (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH))) :
    ∀ x ∈ faceN L, curOf hloc₁ x = curOf hloc₂ x := by
  have key := face_continuation (k := 0) (c := L / 2) (a := L / 2)
    (φ := fun x => curOf hloc₁ x - curOf hloc₂ x) (α₁ := a₁) (α₂ := a₂) (l₁ := l₁) (l₂ := l₂)
    (fun p hp => by
      obtain ⟨r₁, hr₁, h₁⟩ := hloc₁ p hp
      obtain ⟨r₂, hr₂, h₂⟩ := hloc₂ p hp
      obtain ⟨U₁, hU₁⟩ := h₁.witness
      obtain ⟨U₂, hU₂⟩ := h₂.witness
      have hU₁' := CurrentWitness.mono hU₁ (min_le_left r₁ r₂)
      have hU₂' := CurrentWitness.mono hU₂ (min_le_right r₁ r₂)
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, U₁, U₂, hU₁'.1, hU₂'.1, hU₁'.2.1, hU₂'.2.1, hU₁'.2.2.1,
        hU₂'.2.2.1, fun x hx hxF => ?_⟩
      rw [curOf_eq hloc₁ hU₁' hxF hx, curOf_eq hloc₂ hU₂' hxF hx]
      rfl)
    hq (ε := min ε (min (Classical.choose (hloc₁ q hq)) (Classical.choose (hloc₂ q hq))))
    (lt_min hε (lt_min (Classical.choose_spec (hloc₁ q hq)).1 (Classical.choose_spec (hloc₂ q
        hq)).1))
    (fun x hxF hxq => by
      set r₁ := Classical.choose (hloc₁ q hq)
      set r₂ := Classical.choose (hloc₂ q hq)
      obtain ⟨U₁, hU₁⟩ := (Classical.choose_spec (hloc₁ q hq)).2.witness
      obtain ⟨U₂, hU₂⟩ := (Classical.choose_spec (hloc₂ q hq)).2.witness
      set ε' := min ε (min r₁ r₂)
      have hU₁' := CurrentWitness.mono hU₁ ((min_le_right _ _).trans (min_le_left r₁ r₂) : ε' ≤ r₁)
      have hU₂' := CurrentWitness.mono hU₂ ((min_le_right _ _).trans (min_le_right r₁ r₂) : ε' ≤ r₂)
      have hx : x ∈ ball q ε' := mem_ball.2 hxq
      rw [curOf_eq hloc₁ hU₁' hxF hx, curOf_eq hloc₂ hU₂' hxF hx]
      obtain ⟨δ, hδ, hsub⟩ := exists_ball_subset_inter hx hx
      refine face_eq_zero_of_integral
        (f := fun w => affineFn a₁ l₁ w * pd U₁ 0 w - affineFn a₂ l₂ w * pd U₂ 0 w)
        ((continuous_current hU₁'.1).sub (continuous_current hU₂'.1)) hxF hδ fun H hH hs => ?_
      have hs' : tsupport H ⊆ ball q ε' := hs.trans (hsub.trans inter_subset_left)
      rw [← integral_face_sub hH.continuous (continuous_current hU₁'.1)
          (continuous_current hU₂'.1), ← hU₁'.2.2.2 H hH hs', ← hU₂'.2.2.2 H hH hs',
        hdata H hH (hs'.trans (ball_subset_ball (min_le_left _ _))), sub_self])
  exact fun x hx => sub_eq_zero.1 (key x hx)

/-- **Local pairings agree** once the currents agree: for a test `H` supported in a ball where
both conductivities have local currents, and whose face values live on the open face. -/
theorem pairing_eq_of_curOf_eq
    (hloc₁ : ∀ p ∈ faceN L, ∃ r > 0, LocalCurrent hL hc hγ₁ hb₁ a₁ l₁ g hg p r)
    (hloc₂ : ∀ p ∈ faceN L, ∃ r > 0, LocalCurrent hL hc hγ₂ hb₂ a₂ l₂ g hg p r)
    (hcur : ∀ x ∈ faceN L, curOf hloc₁ x = curOf hloc₂ x) {p : R3} {r : ℝ}
    (h₁ : LocalCurrent hL hc hγ₁ hb₁ a₁ l₁ g hg p r) (h₂ : LocalCurrent hL hc hγ₂ hb₂ a₂ l₂ g hg p
        r)
    {H : R3 → ℝ} (hH : ContDiff ℝ ∞ H) (hs : tsupport H ⊆ ball p r)
    (hF : ∀ y ∈ boxCube 2 L, H (boxPoint b3 0 (L / 2) y) ≠ 0 → boxPoint b3 0 (L / 2) y ∈ faceN L) :
    weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH)) =
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
        (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH)) := by
  obtain ⟨U₁, hU₁⟩ := h₁.witness
  obtain ⟨U₂, hU₂⟩ := h₂.witness
  rw [hU₁.2.2.2 H hH hs, hU₂.2.2.2 H hH hs]
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y hy => ?_
  by_cases h0 : H (boxPoint b3 0 (L / 2) y) = 0
  · simp only [h0, zero_mul]
  · have hF' := hF y hy h0
    have hb : boxPoint b3 0 (L / 2) y ∈ ball p r := hs (subset_tsupport _ h0)
    rw [← curOf_eq hloc₁ hU₁ hF' hb, ← curOf_eq hloc₂ hU₂ hF' hb, hcur _ hF']

end Two

/-! ## Cut-offs and a 1D partition of unity -/

section Cutoff

/-- Normal cut-off: `1` at `L/2`, supported in `(L/2 − δ, L/2 + δ)`. -/
def chiNear (L δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - L / 2 + δ) / (δ / 2)) *
    Real.smoothTransition ((L / 2 + δ - t) / (δ / 2))

theorem contDiff_chiNear (L δ : ℝ) : ContDiff ℝ ∞ (chiNear L δ) := by
  unfold chiNear
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem chiNear_half {δ : ℝ} (hδ : 0 < δ) : chiNear L δ (L / 2) = 1 := by
  unfold chiNear
  have h : (L / 2 - L / 2 + δ) / (δ / 2) = 2 := by field_simp; ring
  have h' : (L / 2 + δ - L / 2) / (δ / 2) = 2 := by field_simp; ring
  rw [h, h', Real.smoothTransition.one_of_one_le (by norm_num), one_mul]

theorem abs_sub_lt_of_chiNear_ne {δ t : ℝ} (hδ : 0 < δ) (h : chiNear L δ t ≠ 0) :
    |t - L / 2| < δ := by
  unfold chiNear at h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  rw [abs_lt]
  constructor
  · by_contra hc
    exact h1 (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)))
  · by_contra hc
    exact h2 (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)))

/-- One bump of the partition: `S(t/δ + N + 1 − k) − S(t/δ + N − k)`, centred at `(k − N)δ`. -/
def puBump (δ : ℝ) (N k : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (t / δ + N + 1 - k) - Real.smoothTransition (t / δ + N - k)

theorem contDiff_puBump (δ : ℝ) (N k : ℕ) : ContDiff ℝ ∞ (puBump δ N k) := by
  unfold puBump
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem abs_sub_lt_of_puBump_ne {δ : ℝ} (hδ : 0 < δ) {N k : ℕ} {t : ℝ} (h : puBump δ N k t ≠ 0) :
    |t - ((k : ℝ) - N) * δ| < δ := by
  unfold puBump at h
  have hlt : -1 < t / δ + N - k ∧ t / δ + N - k < 1 := by
    constructor
    · by_contra hc
      exact h (by rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero])
    · by_contra hc
      exact h (by rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), sub_self])
  have e : t - ((k : ℝ) - N) * δ = (t / δ + N - k) * δ := by field_simp; ring
  rw [e, abs_mul, abs_of_pos hδ]
  have : |t / δ + N - k| < 1 := abs_lt.2 hlt
  nlinarith

theorem sum_puBump (δ : ℝ) (N : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (2 * N + 1), puBump δ N k t =
      Real.smoothTransition (t / δ + N + 1) - Real.smoothTransition (t / δ - N) := by
  have h := Finset.sum_range_sub' (fun k : ℕ => Real.smoothTransition (t / δ + N + 1 - k))
    (2 * N + 1)
  have e : ∀ k : ℕ, puBump δ N k t = Real.smoothTransition (t / δ + N + 1 - k) -
      Real.smoothTransition (t / δ + N + 1 - ((k + 1 : ℕ) : ℝ)) := by
    intro k
    unfold puBump
    congr 2
    push_cast; ring
  simp_rw [e]
  rw [h]
  congr 1
  · simp
  · congr 1; push_cast; ring

theorem sum_puBump_eq_one {δ : ℝ} (hδ : 0 < δ) {N : ℕ} {t : ℝ} (ht : |t| ≤ N * δ) :
    ∑ k ∈ Finset.range (2 * N + 1), puBump δ N k t = 1 := by
  rw [sum_puBump, abs_le] at *
  have h1 : -(N : ℝ) ≤ t / δ := by rw [le_div_iff₀ hδ]; linarith
  have h2 : t / δ ≤ N := by rw [div_le_iff₀ hδ]; linarith
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

end Cutoff

/-! ## Globalization: from local currents to every test with face values in a compact subface -/

section Globalize

variable {hL : 0 < L} {hc : 0 < c} {γ₁ γ₂ : R3 → ℝ} {hγ₁ : Continuous γ₁} {hγ₂ : Continuous γ₂}
  {hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C} {hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C}
  {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ} {g : R3 → ℝ} {hg : ContDiff ℝ ∞ g}

theorem pairing_add_right {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous (fun x =>
    A x i j))
    {c_min C_max : ℝ} (hc_min : 0 < c_min) (hE : IsAnisoElliptic c_min C_max A) (u v₁ v₂ : H1Box3
        L) :
    weakAnisoDtNPairing hL hc_min hA hE u (v₁ + v₂) =
      weakAnisoDtNPairing hL hc_min hA hE u v₁ + weakAnisoDtNPairing hL hc_min hA hE u v₂ := by
  unfold weakAnisoDtNPairing
  exact h1AnisoBilin_add_right hc_min hA hE _ _ _

theorem pairing_zero_right {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    {c_min C_max : ℝ} (hc_min : 0 < c_min) (hE : IsAnisoElliptic c_min C_max A) (u : H1Box3 L) :
    weakAnisoDtNPairing hL hc_min hA hE u 0 = 0 := by
  have h := pairing_add_right (hL := hL) hA hc_min hE u 0 0
  rw [add_zero] at h
  linarith

/-- Tests on which the two pairings with `g` agree. -/
def GoodTest (hL : 0 < L) (hc : 0 < c) (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C) (g : R3 → ℝ)
    (hg : ContDiff ℝ ∞ g) (H : R3 → ℝ) : Prop :=
  ∃ hH : ContDiff ℝ ∞ H,
    weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH)) =
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
        (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH))

theorem goodTest_zero : GoodTest hL hc hγ₁ hγ₂ hb₁ hb₂ g hg 0 := by
  refine ⟨contDiff_const, ?_⟩
  rw [embH1_zero, pairing_zero_right, pairing_zero_right]

theorem goodTest_add {H H' : R3 → ℝ} (h : GoodTest hL hc hγ₁ hγ₂ hb₁ hb₂ g hg H)
    (h' : GoodTest hL hc hγ₁ hγ₂ hb₁ hb₂ g hg H') : GoodTest hL hc hγ₁ hγ₂ hb₁ hb₂ g hg (H +
        H') := by
  obtain ⟨hH, e⟩ := h
  obtain ⟨hH', e'⟩ := h'
  refine ⟨hH.add hH', ?_⟩
  rw [embH1_add hL (contDiff_one_of_top hH) (contDiff_one_of_top hH'),
    pairing_add_right, pairing_add_right, e, e']

theorem goodTest_sum {ι : Type*} (s : Finset ι) {P : ι → R3 → ℝ}
    (h : ∀ i ∈ s, GoodTest hL hc hγ₁ hγ₂ hb₁ hb₂ g hg (P i)) :
    GoodTest hL hc hγ₁ hγ₂ hb₁ hb₂ g hg (∑ i ∈ s, P i) :=
  Finset.sum_induction P (GoodTest hL hc hγ₁ hγ₂ hb₁ hb₂ g hg) (fun _ _ => goodTest_add)
    goodTest_zero h

theorem contDiff_projk0 (L : ℝ) : ContDiff ℝ ∞ (projk 0 (L / 2)) := by
  unfold projk
  have h0 : ContDiff ℝ ∞ (fun x : E3 => x 0) := (by fun_prop : ContDiff ℝ ∞ (fun x : R3 => x 0))
  exact contDiff_id.add ((contDiff_const.sub h0).smul contDiff_const)

theorem projk0_apply0 (x : R3) : projk 0 (L / 2) x 0 = L / 2 := by simp [projk_apply]
theorem projk0_apply1 (x : R3) : projk 0 (L / 2) x 1 = x 1 := by simp [projk_apply]
theorem projk0_apply2 (x : R3) : projk 0 (L / 2) x 2 = x 2 := by simp [projk_apply]

theorem isBoxBdryPoint_projk0 (hL : 0 < L) {x : R3} (hx : ∀ k, |x k| ≤ L / 2) :
    IsBoxBdryPoint L (projk 0 (L / 2) x) := by
  have h2 : |L / 2| = L / 2 := abs_of_pos (half_pos hL)
  refine ⟨fun k => ?_, 0, by rw [projk0_apply0, h2]⟩
  rw [projk_apply]
  split_ifs
  · rw [h2]
  · exact hx k

theorem dist_lt_of_coords {x y : R3} {δ : ℝ} (hδ : 0 < δ) (h0 : |x 0 - y 0| ≤ δ)
    (h1 : |x 1 - y 1| ≤ δ) (h2 : |x 2 - y 2| ≤ δ) : dist x y < 2 * δ := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs, sq_abs, Real.sqrt_lt' (by linarith)]
  have e0 : (x 0 - y 0) ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have e1 : (x 1 - y 1) ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have e2 : (x 2 - y 2) ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  nlinarith

/-- **Globalization.** Under the hypotheses of `curOf_eq_curOf`, the two pairings with `g` agree
on every smooth test whose boundary values vanish off a compact square `|x₁|, |x₂| ≤ a' < L/2` of
the output face. -/
theorem pairing_eq_of_face_values
    (hloc₁ : ∀ p ∈ faceN L, ∃ r > 0, LocalCurrent hL hc hγ₁ hb₁ a₁ l₁ g hg p r)
    (hloc₂ : ∀ p ∈ faceN L, ∃ r > 0, LocalCurrent hL hc hγ₂ hb₂ a₂ l₂ g hg p r)
    {q : R3} (hq : q ∈ faceN L) {ε : ℝ} (hε : 0 < ε)
    (hdata : ∀ H : R3 → ℝ, ∀ hH : ContDiff ℝ ∞ H, tsupport H ⊆ ball q ε →
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
          (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH)) =
        weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
          (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH)))
    {H : R3 → ℝ} (hH : ContDiff ℝ ∞ H) {a' : ℝ} (ha' : a' < L / 2)
    (hHb : ∀ x, IsBoxBdryPoint L x → H x ≠ 0 → x 0 = L / 2 ∧ |x 1| ≤ a' ∧ |x 2| ≤ a') :
    weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH)) =
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
        (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH)) := by
  have hcur := curOf_eq_curOf hloc₁ hloc₂ hq hε hdata
  -- enlarge `a'` to be nonnegative, and leave room `a'' − a'` for the grid
  set b' := max a' 0 with hb'
  have hb'L : b' < L / 2 := max_lt ha' (half_pos hL)
  have hb'0 : 0 ≤ b' := le_max_right _ _
  have hHb' : ∀ x, IsBoxBdryPoint L x → H x ≠ 0 → x 0 = L / 2 ∧ |x 1| ≤ b' ∧ |x 2| ≤ b' :=
    fun x hx h0 => let h := hHb x hx h0; ⟨h.1, h.2.1.trans (le_max_left _ _),
      h.2.2.trans (le_max_left _ _)⟩
  set a'' := (b' + L / 2) / 2 with ha''
  have ha''L : a'' < L / 2 := by linarith
  have hba : b' < a'' := by linarith
  -- the compact square of face points and its Lebesgue number for the local-current balls
  set K := boxPoint b3 0 (L / 2) '' (Set.univ.pi fun _ : Fin 2 => Icc (-a'') a'') with hK
  have hKc : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (continuous_boxPoint b3 0 (L / 2))
  have hKF : K ⊆ faceN L := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [mem_univ_pi, mem_Icc] at hy
    refine mem_faceN.2 ⟨bp_apply0 L y, ?_, ?_⟩
    · rw [bp_apply1, abs_lt]; constructor <;> linarith [(hy 0).1, (hy 0).2]
    · rw [bp_apply2, abs_lt]; constructor <;> linarith [(hy 1).1, (hy 1).2]
  let ι := {pr : R3 × ℝ // LocalCurrent hL hc hγ₁ hb₁ a₁ l₁ g hg pr.1 pr.2 ∧
    LocalCurrent hL hc hγ₂ hb₂ a₂ l₂ g hg pr.1 pr.2}
  obtain ⟨δL, hδL, hleb⟩ := lebesgue_number_lemma_of_metric (c := fun i : ι => ball i.1.1 i.1.2)
    hKc (fun _ => isOpen_ball) (by
      intro x hx
      obtain ⟨r₁, hr₁, h₁⟩ := hloc₁ x (hKF hx)
      obtain ⟨r₂, hr₂, h₂⟩ := hloc₂ x (hKF hx)
      exact mem_iUnion.2 ⟨⟨(x, min r₁ r₂), h₁.mono (min_le_left _ _), h₂.mono (min_le_right _ _)⟩,
        mem_ball_self (lt_min hr₁ hr₂)⟩)
  set δ := min (min (δL / 2) (L / 4)) (a'' - b') with hδ
  have hδ0 : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hδL' : δ ≤ δL / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδL4 : δ ≤ L / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδa : δ ≤ a'' - b' := min_le_right _ _
  set N : ℕ := ⌈b' / δ⌉₊ with hN
  have hNδ : b' ≤ N * δ := by
    have := Nat.le_ceil (b' / δ)
    rw [div_le_iff₀ hδ0] at this; exact this
  have hNδ' : (N : ℝ) * δ ≤ b' + δ := by
    have := Nat.ceil_lt_add_one (div_nonneg hb'0 hδ0.le)
    rw [← hN] at this
    have : (N : ℝ) * δ < (b' / δ + 1) * δ := mul_lt_mul_of_pos_right this hδ0
    rw [add_mul, div_mul_cancel₀ _ hδ0.ne', one_mul] at this
    linarith
  -- the pieces
  set Hp : R3 → ℝ := fun x => H (projk 0 (L / 2) x) with hHp
  have hHpd : ContDiff ℝ ∞ Hp := hH.comp (contDiff_projk0 L)
  set P : ℕ → ℕ → R3 → ℝ := fun k m x =>
    chiNear L δ (x 0) * Hp x * puBump δ N k (x 1) * puBump δ N m (x 2) with hP
  set H' : R3 → ℝ := fun x => chiNear L δ (x 0) * Hp x *
    (∑ k ∈ Finset.range (2 * N + 1), puBump δ N k (x 1)) *
      (∑ m ∈ Finset.range (2 * N + 1), puBump δ N m (x 2)) with hH'
  have hc0 : ContDiff ℝ ∞ (fun x : R3 => x 0) := (by fun_prop : ContDiff ℝ ∞ (fun x : R3 => x 0))
  have hc1 : ContDiff ℝ ∞ (fun x : R3 => x 1) := (by fun_prop : ContDiff ℝ ∞ (fun x : R3 => x 1))
  have hc2 : ContDiff ℝ ∞ (fun x : R3 => x 2) := (by fun_prop : ContDiff ℝ ∞ (fun x : R3 => x 2))
  have hPd : ∀ k m, ContDiff ℝ ∞ (P k m) := fun k m =>
    ((((contDiff_chiNear L δ).comp hc0).mul hHpd).mul ((contDiff_puBump δ N k).comp hc1)).mul
      ((contDiff_puBump δ N m).comp hc2)
  have hH'eq : H' = ∑ k ∈ Finset.range (2 * N + 1), ∑ m ∈ Finset.range (2 * N + 1), P k m := by
    ext x
    simp only [hH', hP, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hH'd : ContDiff ℝ ∞ H' := by
    have e : H' = fun x => ∑ k ∈ Finset.range (2 * N + 1), ∑ m ∈ Finset.range (2 * N +
        1), P k m x := by
      rw [hH'eq]; ext x; simp [Finset.sum_apply]
    rw [e]
    exact ContDiff.sum fun k _ => ContDiff.sum fun m _ => hPd k m
  -- boundary values of `H'` and `H` agree
  have hbd : ∀ x, IsBoxBdryPoint L x → H x = H' x := by
    intro x hx
    by_cases hp0 : Hp x = 0
    · have : H x = 0 := by
        by_cases hx0 : x 0 = L / 2
        · have := projk_of_plane (k := 0) hx0
          simpa [hHp, this] using hp0
        · by_contra hne; exact hx0 (hHb' x hx hne).1
      simp [hH', hp0, this]
    · obtain ⟨-, h1, h2⟩ := hHb' _ (isBoxBdryPoint_projk0 hL hx.1) hp0
      rw [projk0_apply1] at h1
      rw [projk0_apply2] at h2
      have hs1 := sum_puBump_eq_one hδ0 (N := N) (t := x 1) (h1.trans hNδ)
      have hs2 := sum_puBump_eq_one hδ0 (N := N) (t := x 2) (h2.trans hNδ)
      simp only [hH', hs1, hs2, mul_one]
      by_cases hx0 : x 0 = L / 2
      · rw [hx0, chiNear_half hδ0, one_mul, hHp]
        simp only
        rw [projk_of_plane (k := 0) hx0]
      · have hHx : H x = 0 := by by_contra hne; exact hx0 (hHb' x hx hne).1
        have hx0' : x 0 = -(L / 2) := by
          obtain ⟨hall, k, hk⟩ := hx
          fin_cases k
          · rcases abs_eq (half_pos hL).le |>.1 hk with h | h
            · exact absurd h hx0
            · exact h
          · exfalso; simp at hk; linarith
          · exfalso; simp at hk; linarith
        have hχ : chiNear L δ (x 0) = 0 := by
          by_contra hne
          have := abs_sub_lt_of_chiNear_ne (L := L) hδ0 hne
          rw [hx0', abs_lt] at this
          linarith
        rw [hHx, hχ, zero_mul]
  -- each piece is good
  have hgood : ∀ k ∈ Finset.range (2 * N + 1), ∀ m ∈ Finset.range (2 * N + 1),
      GoodTest hL hc hγ₁ hγ₂ hb₁ hb₂ g hg (P k m) := by
    intro k hk m hm
    have hgrid : ∀ j ∈ Finset.range (2 * N + 1), |((j : ℝ) - N) * δ| ≤ a'' := by
      intro j hj
      have hj' : (j : ℝ) ≤ 2 * N := by
        have := Finset.mem_range.1 hj
        exact_mod_cast Nat.lt_succ_iff.1 this
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      rw [abs_mul, abs_of_pos hδ0]
      have : |(j : ℝ) - N| ≤ N := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
    set ck : ℝ := ((k : ℝ) - N) * δ
    set cm : ℝ := ((m : ℝ) - N) * δ
    set cc : R3 := boxPoint b3 0 (L / 2) ![ck, cm]
    have hcK : cc ∈ K := by
      refine ⟨![ck, cm], fun i _ => ?_, rfl⟩
      fin_cases i
      · exact abs_le.1 (hgrid k hk)
      · exact abs_le.1 (hgrid m hm)
    obtain ⟨i, hi⟩ := hleb cc hcK
    -- the support of the piece
    set S : Set R3 := {x | |x 0 - L / 2| ≤ δ ∧ |x 1 - ck| ≤ δ ∧ |x 2 - cm| ≤ δ}
    have hco : ∀ (j : Fin 3) (t : ℝ), Continuous fun x : R3 => |x j - t| := fun j t =>
      ((contDiff_piLp_apply (p := 2) (𝕜 := ℝ) (n := 0) (i := j)).continuous.sub
        continuous_const).abs
    have hSc : IsClosed S :=
      (isClosed_le (hco 0 _) continuous_const).inter
        ((isClosed_le (hco 1 _) continuous_const).inter (isClosed_le (hco 2 _) continuous_const))
    have hPS : Function.support (P k m) ⊆ S := by
      intro x hx
      have hx' : P k m x ≠ 0 := hx
      simp only [hP, ne_eq, mul_eq_zero, not_or] at hx'
      exact ⟨(abs_sub_lt_of_chiNear_ne hδ0 hx'.1.1.1).le, (abs_sub_lt_of_puBump_ne hδ0 hx'.1.2).le,
        (abs_sub_lt_of_puBump_ne hδ0 hx'.2).le⟩
    have hSball : S ⊆ ball cc δL := by
      intro x hx
      rw [mem_ball]
      have hc0' : cc 0 = L / 2 := bp_apply0 L _
      have hc1' : cc 1 = ck := by simp [cc, bp_apply1]
      have hc2' : cc 2 = cm := by simp [cc, bp_apply2]
      have := dist_lt_of_coords hδ0 (x := x) (y := cc) (by rw [hc0']; exact hx.1)
        (by rw [hc1']; exact hx.2.1) (by rw [hc2']; exact hx.2.2)
      linarith
    have hts : tsupport (P k m) ⊆ ball i.1.1 i.1.2 :=
      (closure_minimal hPS hSc).trans (hSball.trans hi)
    refine ⟨hPd k m, pairing_eq_of_curOf_eq hloc₁ hloc₂ hcur i.2.1 i.2.2 (hPd k m) hts ?_⟩
    intro y hy hy0
    have hpl : boxPoint b3 0 (L / 2) y 0 = L / 2 := bp_apply0 L y
    have hHy : H (boxPoint b3 0 (L / 2) y) ≠ 0 := by
      intro h0
      apply hy0
      simp only [hP, hHp, projk_of_plane (k := 0) hpl, h0, mul_zero, zero_mul]
    have hbdy := isBoxBdryPoint_boxPoint (L := L) 0 hy (t := L / 2) (abs_of_pos (half_pos hL))
    obtain ⟨-, h1, h2⟩ := hHb' _ hbdy hHy
    exact mem_faceN.2 ⟨hpl, h1.trans_lt hb'L, h2.trans_lt hb'L⟩
  have e := weakAnisoDtNPairing_congr_bdry hL hc (continuous_isoMat3 hγ₁)
    (isAnisoElliptic_isoMat3 hb₁) (hg.of_le (by simp)) (hg.of_le (by simp)) (hH.of_le (by simp))
    (hH'd.of_le (by simp)) (fun _ _ => rfl) hbd
  have e' := weakAnisoDtNPairing_congr_bdry hL hc (continuous_isoMat3 hγ₂)
    (isAnisoElliptic_isoMat3 hb₂) (hg.of_le (by simp)) (hg.of_le (by simp)) (hH.of_le (by simp))
    (hH'd.of_le (by simp)) (fun _ _ => rfl) hbd
  have hgH' : GoodTest hL hc hγ₁ hγ₂ hb₁ hb₂ g hg H' := hH'eq ▸ goodTest_sum
    (Finset.range (2 * N + 1)) (fun k hk => goodTest_sum (Finset.range (2 * N + 1)) (fun m hm =>
        hgood k hk m hm))
  obtain ⟨hd, hsum⟩ := hgH'
  exact e.trans (hsum.trans e'.symm)

/-- A compact subset of `(-L/2, L/2)` lies in some `[-a', a']` with `a' < L/2`. -/
theorem exists_bound_of_tsupport {θ : ℝ → ℝ} (hθ : HasCompactSupport θ) (hL : 0 < L)
    (hsub : ∀ t ∈ tsupport θ, |t| < L / 2) : ∃ a' < L / 2, ∀ t ∈ tsupport θ, |t| ≤ a' := by
  rcases (tsupport θ).eq_empty_or_nonempty with he | hne
  · exact ⟨0, half_pos hL, by simp [he]⟩
  · obtain ⟨t₀, ht₀, hmax⟩ := hθ.isCompact.exists_isMaxOn hne continuous_abs.continuousOn
    exact ⟨|t₀|, hsub t₀ ht₀, fun t ht => hmax ht⟩

/-- **Rung B3 for the step-A output tests.** Under the hypotheses of `curOf_eq_curOf` (local
currents at every point of the open output face, exact data on tests supported in one small ball
`ball q ε` around a face point), the two pairings with `g` agree on every output test
`χ_N(x₀)θ₁(x₁)θ₂(x₂)` of step A, at any admissible edge point `z` and scale `ρ`. -/
theorem pairing_eq_sepOut
    (hloc₁ : ∀ p ∈ faceN L, ∃ r > 0, LocalCurrent hL hc hγ₁ hb₁ a₁ l₁ g hg p r)
    (hloc₂ : ∀ p ∈ faceN L, ∃ r > 0, LocalCurrent hL hc hγ₂ hb₂ a₂ l₂ g hg p r)
    {q : R3} (hq : q ∈ faceN L) {ε : ℝ} (hε : 0 < ε)
    (hdata : ∀ H : R3 → ℝ, ∀ hH : ContDiff ℝ ∞ H, tsupport H ⊆ ball q ε →
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
          (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH)) =
        weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
          (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL H (contDiff_one_of_top hH)))
    {z ρ σ : ℝ} (hρ : 0 < ρ) (hρz : 9 * ρ ≤ L / 2 - |z|) (hσ0 : 0 < σ) (hσL : σ < L / 2)
    {θ₁ θ₂ : ℝ → ℝ} (hθ : IsPatchTest L z ρ θ₁ θ₂) :
    weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
        (embH1 L hL g (contDiff_one_of_top hg))
        (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
          (contDiff_one_of_top (contDiff_sepOut L σ hθ))) =
      weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂)
        (embH1 L hL g (contDiff_one_of_top hg))
        (embH1 L hL (sepTest (chiN L σ) θ₁ θ₂ ∘ (faceIso 0 true).symm)
          (contDiff_one_of_top (contDiff_sepOut L σ hθ))) := by
  have hz1 := le_abs_self z
  have hz2 := neg_abs_le z
  have hw1 : ∀ t ∈ tsupport θ₁, |t| < L / 2 := fun t ht => by
    have := hθ.supp₁ ht
    simp only [win1, mem_Ioo] at this
    exact abs_lt.2 ⟨by linarith, this.2⟩
  have hw2 : ∀ t ∈ tsupport θ₂, |t| < L / 2 := fun t ht => by
    have := hθ.supp₂ ht
    simp only [win2, mem_Ioo] at this
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨a₁', ha₁', hb₁'⟩ := exists_bound_of_tsupport hθ.hasCompactSupport₁ hL hw1
  obtain ⟨a₂', ha₂', hb₂'⟩ := exists_bound_of_tsupport hθ.hasCompactSupport₂ hL hw2
  refine pairing_eq_of_face_values hloc₁ hloc₂ hq hε hdata (contDiff_sepOut L σ hθ)
    (a' := max a₁' a₂') (max_lt ha₁' ha₂') fun x hx hne => ?_
  rw [sepTest_comp_faceIso0_symm] at hne
  obtain ⟨hne', h2⟩ := mul_ne_zero_iff.1 hne
  obtain ⟨hχ, h1⟩ := mul_ne_zero_iff.1 hne'
  have hx1 := subset_tsupport _ h1
  have hx2 := subset_tsupport _ h2
  have ha0 := bdry_coords hx (by decide : (1 : Fin 3) ≠ 2) (hw1 _ hx1) (hw2 _ hx2) 0 (by decide)
    (by decide)
  refine ⟨?_, (hb₁' _ hx1).trans (le_max_left _ _), (hb₂' _ hx2).trans (le_max_right _ _)⟩
  rcases abs_eq (half_pos hL).le |>.1 ha0 with h | h
  · exact h
  · exact absurd (chiN_zero hσL (by rw [h]; linarith)) hχ

end Globalize


end MathlibExt.Analysis.Scattering.AdjacentFaceCurrentContinuation3D
