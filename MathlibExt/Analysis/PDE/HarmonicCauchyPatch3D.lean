/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.PDE.SchrodingerUniqueContinuation3D
public import MathlibExt.Analysis.PDE.WeylLemmaBall
public import MathlibExt.Analysis.PDE.CoordReflectWeyl
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Zero Cauchy data on a flat patch, and continuation of conormal data along a face
(AH106a adjacent-face Calderón, piece P7: Theorem B)

Theorem A of the adjacent-face problem uses data on patches touching the common edge of the
two faces. Theorem B allows the patches anywhere on the two open faces. The step between them
moves the vanishing of a conormal datum along a face. In the Schrödinger gauge the datum near
the face `{x_k = c}` is `φ = s₁ ∂ₖ h₁ - s₂ ∂ₖ h₂`, where `hᵢ` are harmonic near the face, vanish
on it, and `sᵢ` are affine (`√γᵢ` on the boundary layer). `φ` mixes two different harmonic
functions with two different affine weights, so unique continuation does not apply to it
directly. It applies to its **harmonic lift**
```
Vᵢ = sᵢ ∂ₖ hᵢ - (x_k - c) (lᵢ · ∇hᵢ),       V = V₁ - V₂,
```
which is harmonic (`Δ(s ∂ₖ h) = 2 lᵢ·∇∂ₖh = Δ((x_k - c) l·∇h)`), equals `φ` on the plane, and
has `∂ₖ V = 0` on the plane (because `hᵢ = 0` there and `Δhᵢ = 0`). So `V` has zero Cauchy data
wherever `φ = 0`, and vanishes. No real analyticity of harmonic functions is used.

## Results

* `ucp_harmonic`: unique continuation for real harmonic `C²` functions on a connected open set
  (from the Carleman-based `SchrodingerUniqueContinuation3D.unique_continuation`, `q = 0`).
* `integral_indicator_mul_laplacian`: half-space Green identity `∫ 1_H W Δψ = ∫ 1_H ΔW ψ`
  when `W`, `∂ₖW`, `∂ₖ²W` vanish on the plane inside `supp ψ` (line-derivative integration by
  parts; the indicator has a line derivative across the plane only under these conditions,
  `hasLineDerivAt_indicator`).
* `eq_zero_of_cauchy_patch`: `V` smooth and harmonic on a connected open `B`, `V = ∂ₖV = 0` on
  the plane inside a ball `B(q, ε) ⊆ B` centred on the plane ⇒ `V = 0` on `B`.
* `liftV`, `laplacian_liftV_eq_zero`, `liftV_of_plane`, `pd_liftV_of_plane`: the harmonic lift.
* `face_continuation` (**Theorem B core**): if near every point of the face piece
  `{x_k = c, |x_j| < a}` the datum is `aff α₁ l₁ · ∂ₖh₁ - aff α₂ l₂ · ∂ₖh₂` with `hᵢ` smooth,
  harmonic on a ball and zero on the plane there, and `φ` vanishes on an open piece of the face,
  then `φ` vanishes on the whole face piece.
* `eq_zero_on_plane_of_ae_oddRefl`: the smooth representatives returned by piece P1
  (`FaceReflectionWeyl3D.exists_smooth_harmonic_rep_face_ball`, a.e. equal to an odd
  reflection) vanish on the plane, so they meet the hypotheses of `face_continuation`.

## What is not here

The identification of the weak data pairing with the face integral of `φ` (the face Green
identity for the weak solutions, pieces P3/P5) and the final assembly with Theorem A (P6).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Metric Set Topology
open _root_.InnerProductSpace Laplacian
open scoped ContDiff

namespace MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D

open MathlibExt.Analysis.PDE.SchrodingerCarleman3D

/-! ### Calculus helpers for smooth functions on `ℝ³` -/

theorem contDiff_pd_top {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) :
    ContDiff ℝ ∞ (pd f j) := by
  have : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  exact this.clm_apply contDiff_const

theorem pd_add {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    pd (fun y => f y + g y) j x = pd f j x + pd g j x := by
  simp only [pd]; rw [fderiv_fun_add hf hg]; rfl

theorem pd_sub {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    pd (fun y => f y - g y) j x = pd f j x - pd g j x := by
  simp only [pd]; rw [fderiv_fun_sub hf hg]; rfl

theorem pd_mul {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    pd (fun y => f y * g y) j x = pd f j x * g x + f x * pd g j x := by
  simp only [pd]; rw [fderiv_fun_mul hf hg]; simp; ring

theorem pd_const_mul {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (a : ℝ) (j : Fin 3) :
    pd (fun y => a * f y) j x = a * pd f j x := by
  simp only [pd]; rw [fderiv_const_mul hf]; simp

theorem pd_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℝ} {x : E3}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (j : Fin 3) :
    pd (fun y => ∑ i ∈ s, f i y) j x = ∑ i ∈ s, pd (f i) j x := by
  simp only [pd]
  rw [fderiv_fun_sum hf]
  simp

theorem pd_eq_zero_of_eventuallyEq {f : E3 → ℝ} {x : E3} (h : f =ᶠ[𝓝 x] fun _ => 0)
    (j : Fin 3) : pd f j x = 0 := by
  simp [pd, h.fderiv_eq]

theorem pd_coord (j i : Fin 3) (x : E3) : pd (fun y : E3 => y i) j x = if j = i then 1 else 0 := by
  have : (fun y : E3 => y i) = fun y => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) y := rfl
  simp only [pd]
  rw [this, ContinuousLinearMap.fderiv]
  by_cases h : j = i
  · subst h; simp [eb]
  · simp [eb, h, Ne.symm h]

/-! ### Affine functions -/

/-- The affine function `x ↦ α + ∑ⱼ lⱼ xⱼ`. -/
def aff (α : ℝ) (l : Fin 3 → ℝ) (x : E3) : ℝ := α + ∑ j, l j * x j

theorem contDiff_aff (α : ℝ) (l : Fin 3 → ℝ) : ContDiff ℝ ∞ (aff α l) := by
  unfold aff
  refine contDiff_const.add (ContDiff.sum fun j _ => contDiff_const.mul ?_)
  exact (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff

theorem pd_aff (α : ℝ) (l : Fin 3 → ℝ) (j : Fin 3) (x : E3) : pd (aff α l) j x = l j := by
  unfold aff
  have hd : ∀ i, DifferentiableAt ℝ (fun y : E3 => l i * y i) x := fun i =>
    (differentiableAt_const _).mul (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).differentiableAt
  rw [pd_add (differentiableAt_const _) (DifferentiableAt.fun_sum fun i _ => hd i)]
  rw [pd_sum _ (fun i _ => hd i)]
  have : ∀ i, pd (fun y : E3 => l i * y i) j x = if j = i then l i else 0 := fun i => by
    rw [pd_const_mul (f := fun y : E3 => y i)
      ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).differentiableAt), pd_coord]
    split_ifs <;> simp
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [pd]

/-! ### Laplacian of a product with an affine function, and of a partial derivative -/

theorem laplacian_aff_mul (α : ℝ) (l : Fin 3 → ℝ) {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (x : E3) :
    Δ (fun y => aff α l y * g y) x = aff α l x * Δ g x + 2 * ∑ j, l j * pd g j x := by
  have ha := contDiff_aff α l
  have hprod : ContDiff ℝ ∞ (fun y => aff α l y * g y) := ha.mul hg
  rw [laplacian_eq_sum_pd (hprod.of_le (by simp)), laplacian_eq_sum_pd (hg.of_le (by simp)),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : pd (fun y => aff α l y * g y) j = fun y => l j * g y + aff α l y * pd g j y := by
    funext y
    rw [pd_mul (ha.differentiable (by simp) y) (hg.differentiable (by simp) y), pd_aff]
  have hgj := contDiff_pd_top hg j
  rw [h1, pd_add ((contDiff_const.mul hg).differentiable (by simp) x)
    ((ha.mul hgj).differentiable (by simp) x),
    pd_const_mul (hg.differentiable (by simp) x),
    pd_mul (ha.differentiable (by simp) x) (hgj.differentiable (by simp) x), pd_aff]
  ring

/-- `Δ (∂ₖ h) = ∂ₖ (Δ h)` for smooth `h`. -/
theorem laplacian_pd {h : E3 → ℝ} (hh : ContDiff ℝ ∞ h) (k : Fin 3) (x : E3) :
    Δ (pd h k) x = pd (Δ h) k x := by
  have hk := contDiff_pd_top hh k
  have hlap : Δ h = fun y => ∑ j, pd (pd h j) j y := by
    funext y; exact laplacian_eq_sum_pd (hh.of_le (by simp)) y
  rw [laplacian_eq_sum_pd (hk.of_le (by simp)), hlap,
    pd_sum _ (fun j _ => (contDiff_pd_top (contDiff_pd_top hh j) j).differentiable (by simp) x)]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- `∂ⱼ∂ⱼ∂ₖ h = ∂ₖ∂ⱼ∂ⱼ h`
  have e1 : pd h k = fun y => pd h k y := rfl
  have hs : pd (pd h k) j = pd (pd h j) k := by
    funext y; exact pd_pd_symm (hh.of_le (by simp)) k j y
  rw [hs]
  exact pd_pd_symm ((contDiff_pd_top hh j).of_le (by simp)) k j x

/-- A smooth function harmonic on an open set: its partial derivatives are harmonic there. -/
theorem laplacian_pd_eq_zero {h : E3 → ℝ} (hh : ContDiff ℝ ∞ h) {B : Set E3} (hB : IsOpen B)
    (hharm : ∀ x ∈ B, Δ h x = 0) (k : Fin 3) {x : E3} (hx : x ∈ B) : Δ (pd h k) x = 0 := by
  rw [laplacian_pd hh]
  refine pd_eq_zero_of_eventuallyEq ?_ k
  filter_upwards [hB.mem_nhds hx] with y hy using hharm y hy

/-! ### Unique continuation for real harmonic functions -/

/-- **Unique continuation** (real, harmonic): a `C²` function harmonic on a connected open set
and vanishing on a ball inside it vanishes on the whole set (from the Carleman-based
`unique_continuation` for `Δw = q w`, with `q = 0`). -/
theorem ucp_harmonic {Ω : Set E3} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {U : E3 → ℝ} (hU : ContDiff ℝ 2 U) (hharm : ∀ x ∈ Ω, Δ U x = 0)
    {x₀ : E3} {r : ℝ} (hr : 0 < r) (hball : ball x₀ r ⊆ Ω) (hz : ∀ x ∈ ball x₀ r, U x = 0) :
    ∀ x ∈ Ω, U x = 0 := by
  set w : E3 → ℂ := fun x => ((U x : ℝ) : ℂ) with hw
  have hwc : ContDiff ℝ 2 w := Complex.ofRealCLM.contDiff.comp hU
  have hlap : ∀ x, Δ w x = ((Δ U x : ℝ) : ℂ) := fun x => by
    have := (hU.contDiffAt (x := x)).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    simpa [hw, Function.comp_def] using this
  have := SchrodingerUniqueContinuation3D.unique_continuation hΩ hconn hwc
    (q := fun _ => 0) continuousOn_const (fun x hx => by simp [hlap, hharm x hx]) hr hball
    (fun x hx => by simp [hw, hz x hx])
  intro x hx
  simpa [hw] using this x hx

/-! ### Tangential derivatives of a function vanishing on a piece of a plane -/

theorem eb_apply (j i : Fin 3) : eb j i = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [eb]
  · simp [eb, h]

theorem add_smul_eb_apply (x : E3) (t : ℝ) (j i : Fin 3) :
    (x + t • eb j) i = x i + t * (if i = j then 1 else 0) := by
  simp [eb_apply]

theorem norm_eb (j : Fin 3) : ‖eb j‖ = 1 := by simp [eb]

theorem dist_add_smul_eb (x : E3) (t : ℝ) (j : Fin 3) : dist (x + t • eb j) x = |t| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eb, mul_one, Real.norm_eq_abs]

/-- If `f` vanishes on the part of the plane `{x_k = c}` inside an open set `D`, its derivatives
along the plane vanish there. -/
theorem pd_eq_zero_of_vanish_plane {f : E3 → ℝ} {k j : Fin 3} {c : ℝ} {D : Set E3}
    (hD : IsOpen D) (hf : ∀ x ∈ D, x k = c → f x = 0) (hjk : j ≠ k) {x : E3}
    (hdiff : DifferentiableAt ℝ f x) (hx : x ∈ D) (hxk : x k = c) : pd f j x = 0 := by
  have hline := hasDerivAt_line hdiff j
  have hev : (fun t : ℝ => f (x + t • eb j)) =ᶠ[𝓝 0] fun _ => 0 := by
    have hc : Continuous fun t : ℝ => x + t • eb j := by fun_prop
    have : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • eb j ∈ D :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hD.mem_nhds hx)
    filter_upwards [this] with t ht
    exact hf _ ht (by
      rw [add_smul_eb_apply, ite_eq_right_iff.2 (fun h => absurd h (Ne.symm hjk))]
      simpa using hxk)
  exact hline.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)

/-! ### Integration by parts on a half space -/

/-- The closed lower half space `{x | x_k ≤ c}`. -/
def lowerH (k : Fin 3) (c : ℝ) : Set E3 := {x | x k ≤ c}

theorem measurableSet_lowerH (k : Fin 3) (c : ℝ) : MeasurableSet (lowerH k c) :=
  measurableSet_le ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).continuous.measurable) measurable_const

/-- The line derivative of `1_H F` along a coordinate direction. Along the plane no condition is
needed; across the plane `F` and `∂ₖ F` must vanish at the crossing point. -/
theorem hasLineDerivAt_indicator {F : E3 → ℝ} (hF : ContDiff ℝ ∞ F) {k j : Fin 3} {c : ℝ}
    {x : E3} (hcross : j = k → x k = c → F x = 0 ∧ pd F k x = 0) :
    HasLineDerivAt ℝ ((lowerH k c).indicator F) ((lowerH k c).indicator (pd F j) x) x (eb j) := by
  have hlin := hasDerivAt_line (hF.differentiable (by simp) x) j
  unfold HasLineDerivAt
  by_cases hjk : j = k
  · subst hjk
    rcases lt_trichotomy (x j) c with hlt | heq | hgt
    · -- strictly below: eventually equal to `F` along the line
      have hev : (fun t : ℝ => (lowerH j c).indicator F (x + t • eb j)) =ᶠ[𝓝 0]
          fun t => F (x + t • eb j) := by
        have : ∀ᶠ t in 𝓝 (0 : ℝ), x j + t < c := by
          have hc : Continuous fun t : ℝ => x j + t := by fun_prop
          exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hlt))
        filter_upwards [this] with t ht
        rw [indicator_of_mem]
        change (x + t • eb j) j ≤ c
        rw [add_smul_eb_apply, ite_eq_left_iff.2 (fun h => absurd rfl h)]; linarith
      rw [indicator_of_mem (show x ∈ lowerH j c from hlt.le)]
      exact hlin.congr_of_eventuallyEq hev
    · -- on the plane: both one-sided pieces are `o(t)`
      obtain ⟨h0, h1⟩ := hcross rfl heq
      rw [indicator_of_mem (show x ∈ lowerH j c from heq.le), h1]
      rw [h1] at hlin
      rw [hasDerivAt_iff_isLittleO] at hlin ⊢
      refine (Asymptotics.isBigO_of_le _ fun t => ?_).trans_isLittleO hlin
      simp only [zero_smul, add_zero, sub_zero, smul_zero, h0]
      by_cases ht : x + t • eb j ∈ lowerH j c
      · rw [indicator_of_mem ht, indicator_of_mem (show x ∈ lowerH j c from heq.le), h0]
        simp
      · rw [indicator_of_notMem ht]; simp [indicator_of_mem (show x ∈ lowerH j c from heq.le), h0]
    · -- strictly above: eventually zero
      have hev : (fun t : ℝ => (lowerH j c).indicator F (x + t • eb j)) =ᶠ[𝓝 0]
          fun _ => 0 := by
        have : ∀ᶠ t in 𝓝 (0 : ℝ), c < x j + t := by
          have hc : Continuous fun t : ℝ => x j + t := by fun_prop
          exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hgt))
        filter_upwards [this] with t ht
        rw [indicator_of_notMem]
        change ¬ (x + t • eb j) j ≤ c
        rw [add_smul_eb_apply, ite_eq_left_iff.2 (fun h => absurd rfl h)]; linarith
      rw [indicator_of_notMem (show x ∉ lowerH j c from fun h => by
        change x j ≤ c at h; linarith)]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  · -- along the plane the indicator is constant on the line
    have hk : ∀ t : ℝ, (x + t • eb j) k = x k := fun t => by
      rw [add_smul_eb_apply, ite_eq_right_iff.2 (fun h => absurd h (Ne.symm hjk))]; ring
    by_cases hx : x ∈ lowerH k c
    · have he : (fun t : ℝ => (lowerH k c).indicator F (x + t • eb j)) =
          fun t => F (x + t • eb j) := by
        funext t
        rw [indicator_of_mem]
        change (x + t • eb j) k ≤ c
        rw [hk]; exact hx
      rw [he, indicator_of_mem hx]; exact hlin
    · have he : (fun t : ℝ => (lowerH k c).indicator F (x + t • eb j)) = fun _ => 0 := by
        funext t
        rw [indicator_of_notMem]
        intro h
        change (x + t • eb j) k ≤ c at h
        rw [hk] at h; exact hx h
      rw [he, indicator_of_notMem hx]; exact hasDerivAt_const _ _

theorem integrable_indicator_mul {F g : E3 → ℝ} (hF : Continuous F) (hg : Continuous g)
    (hgc : HasCompactSupport g) (k : Fin 3) (c : ℝ) :
    Integrable (fun x => (lowerH k c).indicator F x * g x) := by
  have h : (fun x => (lowerH k c).indicator F x * g x) =
      (lowerH k c).indicator (fun x => F x * g x) := by
    funext x; rw [indicator_mul_left]
  rw [h]
  exact ((hF.mul hg).integrable_of_hasCompactSupport hgc.mul_left).indicator
    (measurableSet_lowerH k c)

theorem hasLineDerivAt_pd {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) (x : E3) :
    HasLineDerivAt ℝ f (pd f j x) x (eb j) :=
  hasDerivAt_line (hf.differentiable (by simp) x) j

/-- **Half-space Green identity.** If `W` and its first two normal derivatives vanish on the
plane `{x_k = c}` inside the support of `ψ`, then `∫ 1_H W Δψ = ∫ 1_H ΔW ψ`. -/
theorem integral_indicator_mul_laplacian {W ψ : E3 → ℝ} (hW : ContDiff ℝ ∞ W)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {k : Fin 3} {c : ℝ}
    (h0 : ∀ x ∈ tsupport ψ, x k = c → W x = 0)
    (h1 : ∀ x ∈ tsupport ψ, x k = c → pd W k x = 0)
    (h2 : ∀ x ∈ tsupport ψ, x k = c → pd (pd W k) k x = 0) :
    ∫ x, (lowerH k c).indicator W x * Δ ψ x = ∫ x, (lowerH k c).indicator (Δ W) x * ψ x := by
  have hlapψ : ∀ x, Δ ψ x = ∑ j, pd (pd ψ j) j x := fun x =>
    laplacian_eq_sum_pd (hψ.of_le (by simp)) x
  have hlapW : ∀ x, (lowerH k c).indicator (Δ W) x =
      ∑ j, (lowerH k c).indicator (pd (pd W j) j) x := fun x => by
    by_cases hx : x ∈ lowerH k c
    · simp only [indicator_of_mem hx]; exact laplacian_eq_sum_pd (hW.of_le (by simp)) x
    · simp [indicator_of_notMem hx]
  have hWj := fun j => contDiff_pd_top hW j
  have hψj := fun j => contDiff_pd_top hψ j
  have hψjj := fun j => contDiff_pd_top (hψj j) j
  have hcj : ∀ j, HasCompactSupport (pd ψ j) := fun j =>
    hψc.mono' ((subset_tsupport _).trans (tsupport_pd_subset ψ j))
  have hcjj : ∀ j, HasCompactSupport (pd (pd ψ j) j) := fun j =>
    (hcj j).mono' ((subset_tsupport _).trans (tsupport_pd_subset _ j))
  -- one coordinate at a time
  have hone : ∀ j, ∫ x, (lowerH k c).indicator W x * pd (pd ψ j) j x =
      ∫ x, (lowerH k c).indicator (pd (pd W j) j) x * ψ x := by
    intro j
    have step1 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ) (v := eb j)
      (f := (lowerH k c).indicator W) (f' := (lowerH k c).indicator (pd W j))
      (g := pd ψ j) (g' := pd (pd ψ j) j)
      (by simpa using integrable_indicator_mul (hWj j).continuous (hψj j).continuous (hcj j) k c)
      (by simpa using integrable_indicator_mul hW.continuous (hψjj j).continuous (hcjj j) k c)
      (by simpa using integrable_indicator_mul hW.continuous (hψj j).continuous (hcj j) k c)
      (fun x hx => hasLineDerivAt_indicator hW fun hjk hxk => by
        subst hjk
        have hxψ : x ∈ tsupport ψ := tsupport_pd_subset ψ _ hx
        exact ⟨h0 x hxψ hxk, h1 x hxψ hxk⟩)
      (fun x _ => hasLineDerivAt_pd (hψj j) j x)
    have step2 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ) (v := eb j)
      (f := (lowerH k c).indicator (pd W j)) (f' := (lowerH k c).indicator (pd (pd W j) j))
      (g := ψ) (g' := pd ψ j)
      (by simpa using (integrable_indicator_mul (contDiff_pd_top (hWj j) j).continuous
            hψ.continuous hψc k c))
      (by simpa using integrable_indicator_mul (hWj j).continuous (hψj j).continuous (hcj j) k c)
      (by simpa using integrable_indicator_mul (hWj j).continuous hψ.continuous hψc k c)
      (fun x hx => hasLineDerivAt_indicator (hWj j) fun hjk hxk => by
        subst hjk
        exact ⟨h1 x hx hxk, h2 x hx hxk⟩)
      (fun x _ => hasLineDerivAt_pd hψ j x)
    simp only [ContinuousLinearMap.mul_apply'] at step1 step2
    rw [step1, step2, neg_neg]
  have hint1 : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x => (lowerH k c).indicator W x * pd (pd ψ j) j x) := fun j _ =>
    integrable_indicator_mul hW.continuous (hψjj j).continuous (hcjj j) k c
  have hint2 : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x => (lowerH k c).indicator (pd (pd W j) j) x * ψ x) := fun j _ =>
    integrable_indicator_mul (contDiff_pd_top (hWj j) j).continuous hψ.continuous hψc k c
  calc ∫ x, (lowerH k c).indicator W x * Δ ψ x
      = ∫ x, ∑ j, (lowerH k c).indicator W x * pd (pd ψ j) j x := by
        congr 1; funext x; rw [hlapψ, Finset.mul_sum]
    _ = ∑ j, ∫ x, (lowerH k c).indicator W x * pd (pd ψ j) j x := integral_finsetSum _ hint1
    _ = ∑ j, ∫ x, (lowerH k c).indicator (pd (pd W j) j) x * ψ x :=
        Finset.sum_congr rfl fun j _ => hone j
    _ = ∫ x, ∑ j, (lowerH k c).indicator (pd (pd W j) j) x * ψ x :=
        (integral_finsetSum _ hint2).symm
    _ = ∫ x, (lowerH k c).indicator (Δ W) x * ψ x := by
        congr 1; funext x; rw [hlapW, Finset.sum_mul]

/-! ### Zero Cauchy data on a flat patch -/

theorem laplacian_eq_zero_of_notMem_tsupport' {ψ : E3 → ℝ} {x : E3} (hx : x ∉ tsupport ψ) :
    Δ ψ x = 0 := by
  have h : ψ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [(laplacian_congr_nhds h).eq_of_nhds]
  simp

theorem integrableOn_ball_of_continuous {f : E3 → ℝ} (hf : Continuous f) (q : E3) (r : ℝ) :
    IntegrableOn f (ball q r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall q r)).mono_set ball_subset_closedBall

theorem ball_shift_subset {q : E3} {ε : ℝ} (hε : 0 < ε) (k : Fin 3) (σ : ℝ) (hσ : |σ| = 1) :
    ball (q + (σ * (ε / 4)) • eb k) (ε / 4) ⊆ ball q (ε / 2) := by
  intro x hx
  rw [mem_ball] at hx ⊢
  have := dist_add_smul_eb q (σ * (ε / 4)) k
  rw [abs_mul, hσ, one_mul, abs_of_pos (by positivity)] at this
  linarith [dist_triangle x (q + (σ * (ε / 4)) • eb k) q]

theorem coord_of_mem_ball_shift {q : E3} {ε : ℝ} (k : Fin 3) (σ : ℝ) {x : E3}
    (hx : x ∈ ball (q + (σ * (ε / 4)) • eb k) (ε / 4)) :
    |x k - (q k + σ * (ε / 4))| < ε / 4 := by
  have h := abs_sub_lt_of_dist_lt' (k := k) hx
  rwa [add_smul_eb_apply, ite_eq_left_iff.2 (fun h => absurd rfl h), mul_one] at h
where
  abs_sub_lt_of_dist_lt' {x p : E3} {r : ℝ} (k : Fin 3) (hx : x ∈ ball p r) :
      |x k - p k| < r := by
    have h1 : |x k - p k| ≤ ‖x - p‖ := by
      have := EuclideanSpace.norm_eq (x - p)
      rw [this]
      calc |x k - p k| = Real.sqrt ((x k - p k) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (∑ j, ‖(x - p) j‖ ^ 2) := by
          apply Real.sqrt_le_sqrt
          have : ((x - p) k) = x k - p k := by simp
          calc (x k - p k) ^ 2 = ‖(x - p) k‖ ^ 2 := by rw [this, Real.norm_eq_abs, sq_abs]
            _ ≤ ∑ j, ‖(x - p) j‖ ^ 2 :=
              Finset.single_le_sum (f := fun j => ‖(x - p) j‖ ^ 2)
                (fun j _ => by positivity) (Finset.mem_univ k)
    rw [mem_ball, dist_eq_norm] at hx
    linarith

/-- **Zero Cauchy data on a flat patch.** `V` smooth and harmonic on a connected open set `B`;
on the piece of the plane `{x_k = c}` inside a ball `B(q, ε) ⊆ B` centred on the plane, `V = 0`
and `∂ₖ V = 0`. Then `V = 0` on `B`.

Route: the second normal derivative also vanishes on the patch (harmonicity, and the tangential
second derivatives vanish), so the half-space Green identity makes `1_{x_k ≤ c} V` weakly
harmonic in `B(q, ε)`. Weyl's lemma gives a smooth harmonic `U` equal to it a.e. on `B(q, ε/2)`;
`U = 0` on the upper half, so `U = 0` by unique continuation; hence `V = 0` on an open piece of
the lower half, and unique continuation again gives `V = 0` on `B`. -/
theorem eq_zero_of_cauchy_patch {V : E3 → ℝ} (hV : ContDiff ℝ ∞ V) {B : Set E3}
    (hB : IsOpen B) (hBc : IsPreconnected B) (hharm : ∀ x ∈ B, Δ V x = 0)
    {k : Fin 3} {c : ℝ} {q : E3} {ε : ℝ} (hε : 0 < ε) (hq : q k = c) (hqB : ball q ε ⊆ B)
    (h0 : ∀ x ∈ ball q ε, x k = c → V x = 0) (h1 : ∀ x ∈ ball q ε, x k = c → pd V k x = 0) :
    ∀ x ∈ B, V x = 0 := by
  have hVd : ∀ j, ContDiff ℝ ∞ (pd V j) := fun j => contDiff_pd_top hV j
  -- tangential derivatives vanish on the patch
  have ht1 : ∀ j, j ≠ k → ∀ x ∈ ball q ε, x k = c → pd V j x = 0 := fun j hj x hx hxk =>
    pd_eq_zero_of_vanish_plane isOpen_ball h0 hj (hV.differentiable (by simp) x) hx hxk
  have ht2 : ∀ j, j ≠ k → ∀ x ∈ ball q ε, x k = c → pd (pd V j) j x = 0 := fun j hj x hx hxk =>
    pd_eq_zero_of_vanish_plane isOpen_ball (ht1 j hj) hj ((hVd j).differentiable (by simp) x) hx
      hxk
  have h2 : ∀ x ∈ ball q ε, x k = c → pd (pd V k) k x = 0 := fun x hx hxk => by
    have hl := hharm x (hqB hx)
    rw [laplacian_eq_sum_pd (hV.of_le (by simp)), ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      Finset.sum_eq_zero (fun j hj => ht2 j (Finset.ne_of_mem_erase hj) x hx hxk),
      add_zero] at hl
    exact hl
  -- the zero extension is weakly harmonic in the ball
  set Z : E3 → ℝ := (lowerH k c).indicator V with hZ
  have hweak : ∀ ψ : E3 → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball q ε →
      ∫ y in ball q ε, Z y * Δ ψ y = 0 := by
    intro ψ hψ hsupp
    have hψc : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q ε)
        ((subset_tsupport ψ).trans (hsupp.trans ball_subset_closedBall))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      have : y ∉ tsupport ψ := fun h => hy (hsupp h)
      simp [laplacian_eq_zero_of_notMem_tsupport' this])]
    rw [hZ, integral_indicator_mul_laplacian hV hψ hψc (fun x hx => h0 x (hsupp hx))
      (fun x hx => h1 x (hsupp hx)) (fun x hx => h2 x (hsupp hx))]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    change (lowerH k c).indicator (Δ V) x * ψ x = 0
    by_cases hx : x ∈ tsupport ψ
    · by_cases hxl : x ∈ lowerH k c
      · rw [indicator_of_mem hxl, hharm x (hqB (hsupp hx)), zero_mul]
      · rw [indicator_of_notMem hxl, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hZint : IntegrableOn Z (ball q ε) :=
    (integrableOn_ball_of_continuous hV.continuous q ε).indicator (measurableSet_lowerH k c)
  obtain ⟨U, hU, hUharm, hUae⟩ :=
    WeylLemmaBall.exists_smooth_harmonic_rep_ball_of_weak hε hZint hweak
  -- `U = 0` on the upper shifted ball
  set qp : E3 := q + ((1 : ℝ) * (ε / 4)) • eb k
  have hqp : ball qp (ε / 4) ⊆ ball q (ε / 2) := ball_shift_subset hε k 1 (by simp)
  have hUp : ∀ x ∈ ball qp (ε / 4), U x = 0 := by
    have hae : U =ᵐ[volume.restrict (ball qp (ε / 4))] fun _ => 0 := by
      have := ae_restrict_of_ae_restrict_of_subset hqp hUae
      filter_upwards [this, ae_restrict_mem measurableSet_ball] with x hx hxb
      rw [hx, hZ, indicator_of_notMem]
      intro hl
      change x k ≤ c at hl
      have := coord_of_mem_ball_shift k 1 hxb
      rw [hq] at this
      have := (abs_lt.1 this).1
      linarith
    exact fun x hx => Measure.eqOn_open_of_ae_eq hae isOpen_ball hU.continuous.continuousOn
      continuousOn_const hx
  have hU0 : ∀ x ∈ ball q (ε / 2), U x = 0 :=
    ucp_harmonic isOpen_ball (convex_ball q (ε / 2)).isPreconnected (hU.of_le (by simp)) hUharm
      (by positivity) hqp hUp
  -- hence `V = 0` on the lower shifted ball
  set qm : E3 := q + ((-1 : ℝ) * (ε / 4)) • eb k
  have hqm : ball qm (ε / 4) ⊆ ball q (ε / 2) := ball_shift_subset hε k (-1) (by simp)
  have hVm : ∀ x ∈ ball qm (ε / 4), V x = 0 := by
    have hae : V =ᵐ[volume.restrict (ball qm (ε / 4))] fun _ => 0 := by
      have := ae_restrict_of_ae_restrict_of_subset hqm hUae
      filter_upwards [this, ae_restrict_mem measurableSet_ball] with x hx hxb
      have hxl : x ∈ lowerH k c := by
        change x k ≤ c
        have := coord_of_mem_ball_shift k (-1) hxb
        rw [hq] at this
        have := (abs_lt.1 this).2
        linarith
      have := hU0 x (hqm hxb)
      rw [hx, hZ, indicator_of_mem hxl] at this
      exact this
    exact fun x hx => Measure.eqOn_open_of_ae_eq hae isOpen_ball hV.continuous.continuousOn
      continuousOn_const hx
  have hqmB : ball qm (ε / 4) ⊆ B :=
    hqm.trans ((ball_subset_ball (by linarith)).trans hqB)
  exact ucp_harmonic hB hBc (hV.of_le (by simp)) hharm (by positivity) hqmB hVm

/-! ### The harmonic lift of the conormal datum -/

/-- The coefficient vector of `x ↦ x_k`. -/
def ek (k : Fin 3) : Fin 3 → ℝ := fun j => if j = k then 1 else 0

theorem aff_ek (k : Fin 3) (c : ℝ) (x : E3) : aff (-c) (ek k) x = x k - c := by
  simp [aff, ek]; ring

/-- `G = l · ∇h`. -/
def gradDot (l : Fin 3 → ℝ) (h : E3 → ℝ) (x : E3) : ℝ := ∑ j, l j * pd h j x

/-- **The harmonic lift** `V = s ∂ₖ h - (x_k - c) (l · ∇h)`, `s = aff α l`. On the plane
`{x_k = c}` it equals `s ∂ₖ h`; it is harmonic where `h` is; and `∂ₖ V = 0` on the plane where
`h` vanishes there. -/
def liftV (k : Fin 3) (c α : ℝ) (l : Fin 3 → ℝ) (h : E3 → ℝ) (x : E3) : ℝ :=
  aff α l x * pd h k x - aff (-c) (ek k) x * gradDot l h x

theorem contDiff_gradDot (l : Fin 3 → ℝ) {h : E3 → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (gradDot l h) :=
  ContDiff.sum fun j _ => contDiff_const.mul (contDiff_pd_top hh j)

theorem contDiff_liftV (k : Fin 3) (c α : ℝ) (l : Fin 3 → ℝ) {h : E3 → ℝ}
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (liftV k c α l h) :=
  ((contDiff_aff α l).mul (contDiff_pd_top hh k)).sub
    ((contDiff_aff (-c) (ek k)).mul (contDiff_gradDot l hh))

theorem liftV_of_plane {k : Fin 3} {c α : ℝ} {l : Fin 3 → ℝ} {h : E3 → ℝ} {x : E3}
    (hx : x k = c) : liftV k c α l h x = aff α l x * pd h k x := by
  simp [liftV, aff_ek, hx]

theorem pd_gradDot (l : Fin 3 → ℝ) {h : E3 → ℝ} (hh : ContDiff ℝ ∞ h) (i : Fin 3) (x : E3) :
    pd (gradDot l h) i x = ∑ j, l j * pd (pd h j) i x := by
  unfold gradDot
  rw [pd_sum _ (fun j _ => ((contDiff_const.mul (contDiff_pd_top hh j)).differentiable
    (by simp) x))]
  exact Finset.sum_congr rfl fun j _ =>
    pd_const_mul ((contDiff_pd_top hh j).differentiable (by simp) x) _ _

theorem laplacian_gradDot_eq_zero (l : Fin 3 → ℝ) {h : E3 → ℝ} (hh : ContDiff ℝ ∞ h)
    {B : Set E3} (hB : IsOpen B) (hharm : ∀ x ∈ B, Δ h x = 0) {x : E3} (hx : x ∈ B) :
    Δ (gradDot l h) x = 0 := by
  rw [laplacian_eq_sum_pd ((contDiff_gradDot l hh).of_le (by simp))]
  have hpi : ∀ i, pd (gradDot l h) i = fun y => ∑ j, l j * pd (pd h j) i y := fun i => by
    funext y; exact pd_gradDot l hh i y
  have : ∀ i, pd (pd (gradDot l h) i) i x = ∑ j, l j * pd (pd (pd h j) i) i x := fun i => by
    rw [hpi i, pd_sum _ (fun j _ => ((contDiff_const.mul
      (contDiff_pd_top (contDiff_pd_top hh j) i)).differentiable (by simp) x))]
    exact Finset.sum_congr rfl fun j _ =>
      pd_const_mul ((contDiff_pd_top (contDiff_pd_top hh j) i).differentiable (by simp) x) _ _
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, ← laplacian_eq_sum_pd ((contDiff_pd_top hh j).of_le (by simp)),
    laplacian_pd_eq_zero hh hB hharm j hx, mul_zero]

/-- The lift is harmonic where `h` is. -/
theorem laplacian_liftV_eq_zero (k : Fin 3) (c α : ℝ) (l : Fin 3 → ℝ) {h : E3 → ℝ}
    (hh : ContDiff ℝ ∞ h) {B : Set E3} (hB : IsOpen B) (hharm : ∀ x ∈ B, Δ h x = 0)
    {x : E3} (hx : x ∈ B) : Δ (liftV k c α l h) x = 0 := by
  have hA : ContDiff ℝ ∞ (fun y => aff α l y * pd h k y) :=
    (contDiff_aff α l).mul (contDiff_pd_top hh k)
  have hT : ContDiff ℝ ∞ (fun y => aff (-c) (ek k) y * gradDot l h y) :=
    (contDiff_aff (-c) (ek k)).mul (contDiff_gradDot l hh)
  have hsplit : liftV k c α l h =
      (fun y => aff α l y * pd h k y) - (fun y => aff (-c) (ek k) y * gradDot l h y) := by
    funext y; rfl
  rw [hsplit, (hA.contDiffAt.of_le (by simp)).laplacian_sub (hT.contDiffAt.of_le (by simp)),
    laplacian_aff_mul α l (contDiff_pd_top hh k), laplacian_aff_mul (-c) (ek k)
      (contDiff_gradDot l hh), laplacian_pd_eq_zero hh hB hharm k hx,
    laplacian_gradDot_eq_zero l hh hB hharm hx]
  simp only [ek, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mul_zero, zero_add, pd_gradDot l hh]
  have hs : ∀ j, pd (pd h k) j x = pd (pd h j) k x := fun j =>
    pd_pd_symm (hh.of_le (by simp)) k j x
  simp only [hs]
  ring

/-- `∂ₖ V = 0` on the plane where `h` vanishes on the plane and is harmonic. -/
theorem pd_liftV_of_plane (k : Fin 3) (c α : ℝ) (l : Fin 3 → ℝ) {h : E3 → ℝ}
    (hh : ContDiff ℝ ∞ h) {D : Set E3} (hD : IsOpen D) (hzero : ∀ x ∈ D, x k = c → h x = 0)
    (hharm : ∀ x ∈ D, Δ h x = 0) {x : E3} (hx : x ∈ D) (hxk : x k = c) :
    pd (liftV k c α l h) k x = 0 := by
  have hhd := fun j => contDiff_pd_top hh j
  have ht1 : ∀ j, j ≠ k → ∀ y ∈ D, y k = c → pd h j y = 0 := fun j hj y hy hyk =>
    pd_eq_zero_of_vanish_plane hD hzero hj (hh.differentiable (by simp) y) hy hyk
  have ht2 : ∀ j, j ≠ k → pd (pd h j) j x = 0 := fun j hj =>
    pd_eq_zero_of_vanish_plane hD (ht1 j hj) hj ((hhd j).differentiable (by simp) x) hx hxk
  have hkk : pd (pd h k) k x = 0 := by
    have hl := hharm x hx
    rw [laplacian_eq_sum_pd (hh.of_le (by simp)), ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      Finset.sum_eq_zero (fun j hj => ht2 j (Finset.ne_of_mem_erase hj)), add_zero] at hl
    exact hl
  have hG : gradDot l h x = l k * pd h k x := by
    unfold gradDot
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      Finset.sum_eq_zero (fun j hj => by rw [ht1 j (Finset.ne_of_mem_erase hj) x hx hxk,
        mul_zero]), add_zero]
  unfold liftV
  rw [pd_sub (((contDiff_aff α l).mul (hhd k)).differentiable (by simp) x)
      (((contDiff_aff (-c) (ek k)).mul (contDiff_gradDot l hh)).differentiable (by simp) x),
    pd_mul ((contDiff_aff α l).differentiable (by simp) x) ((hhd k).differentiable (by simp) x),
    pd_mul ((contDiff_aff (-c) (ek k)).differentiable (by simp) x)
      ((contDiff_gradDot l hh).differentiable (by simp) x),
    pd_aff, pd_aff, hkk, hG, aff_ek, hxk]
  simp [ek]

/-! ### Continuation of the conormal datum along a face -/

/-- The open piece `{x_k = c, |x_j| < a (j ≠ k)}` of the plane. -/
def facePiece (k : Fin 3) (c a : ℝ) : Set E3 := {x | x k = c ∧ ∀ j, j ≠ k → x j ∈ Ioo (-a) a}

theorem convex_facePiece (k : Fin 3) (c a : ℝ) : Convex ℝ (facePiece k c a) := by
  rintro x ⟨hxk, hx⟩ y ⟨hyk, hy⟩ s t hs ht hst
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hxk, hyk]
    rw [← add_mul, hst, one_mul]
  · simpa using (convex_Ioo (-a) a) (hx j hj) (hy j hj) hs ht hst

/-- Projection onto the plane `{x_k = c}`. -/
def projk (k : Fin 3) (c : ℝ) (x : E3) : E3 := x + (c - x k) • eb k

theorem projk_apply (k : Fin 3) (c : ℝ) (x : E3) (i : Fin 3) :
    projk k c x i = if i = k then c else x i := by
  unfold projk
  rw [add_smul_eb_apply]
  split_ifs <;> simp_all

theorem projk_of_plane {k : Fin 3} {c : ℝ} {x : E3} (hx : x k = c) : projk k c x = x := by
  simp [projk, hx]

theorem dist_projk_le (k : Fin 3) (c : ℝ) (x y : E3) :
    dist (projk k c x) (projk k c y) ≤ dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  rw [projk_apply, projk_apply]
  split_ifs
  · rw [dist_self, sq, zero_mul]; exact sq_nonneg _
  · exact le_rfl

theorem abs_coord_sub_le_dist (x y : E3) (j : Fin 3) : |x j - y j| ≤ dist x y := by
  rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have := Finset.single_le_sum (f := fun i => dist (x i) (y i) ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j)
  simpa [Real.dist_eq, sq_abs] using this

/-- **Continuation along a face (Theorem B core).** Near every point `p` of the face piece the
datum `φ` is `s₁ ∂ₖ h₁ - s₂ ∂ₖ h₂` for smooth `hᵢ`, harmonic on a ball `B(p, r)` and vanishing on
the plane there, with affine `sᵢ = aff αᵢ lᵢ` (the same `sᵢ` at every `p`). If `φ` vanishes on
an open piece of the face, it vanishes on the whole face. -/
theorem face_continuation {k : Fin 3} {c a : ℝ} {φ : E3 → ℝ} {α₁ α₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
    (hloc : ∀ p ∈ facePiece k c a, ∃ r > 0, ∃ h₁ h₂ : E3 → ℝ, ContDiff ℝ ∞ h₁ ∧
      ContDiff ℝ ∞ h₂ ∧ (∀ x ∈ ball p r, Δ h₁ x = 0) ∧ (∀ x ∈ ball p r, Δ h₂ x = 0) ∧
      (∀ x ∈ ball p r, x k = c → h₁ x = 0) ∧ (∀ x ∈ ball p r, x k = c → h₂ x = 0) ∧
      ∀ x ∈ ball p r, x ∈ facePiece k c a →
        φ x = aff α₁ l₁ x * pd h₁ k x - aff α₂ l₂ x * pd h₂ k x)
    {q : E3} (hq : q ∈ facePiece k c a) {ε : ℝ} (hε : 0 < ε)
    (hzero : ∀ x ∈ facePiece k c a, dist x q < ε → φ x = 0) :
    ∀ x ∈ facePiece k c a, φ x = 0 := by
  set F := facePiece k c a
  set u : Set E3 := {x | ∃ δ > 0, ∀ z ∈ F, dist z (projk k c x) < δ → φ z = 0} with hu
  have hu_open : IsOpen u := by
    rw [Metric.isOpen_iff]
    rintro x ⟨δ, hδ, hx⟩
    refine ⟨δ / 2, by positivity, fun x' hx' => ⟨δ / 2, by positivity, fun z hz hzd => hx z hz ?_⟩⟩
    have := dist_projk_le k c x' x
    rw [mem_ball] at hx'
    linarith [dist_triangle z (projk k c x') (projk k c x)]
  have hqu : q ∈ u := ⟨ε, hε, fun z hz hzd => hzero z hz (by rwa [projk_of_plane hq.1] at hzd)⟩
  have hsub : F ⊆ u := by
    refine (convex_facePiece k c a).isPreconnected.subset_of_closure_inter_subset hu_open
      ⟨q, hq, hqu⟩ ?_
    rintro x ⟨hxc, hxF⟩
    obtain ⟨r₀, hr₀, h₁, h₂, hh₁, hh₂, hΔ₁, hΔ₂, hz₁, hz₂, hφ⟩ := hloc x hxF
    -- shrink so that the plane part of the ball lies in the face piece
    set m : ℝ := ⨅ j : {j : Fin 3 // j ≠ k}, (a - |x j.1|) with hm
    have hm_pos : 0 < m := by
      have : Nonempty {j : Fin 3 // j ≠ k} := by
        by_cases h0 : k = 0
        · exact ⟨⟨1, by rw [h0]; decide⟩⟩
        · exact ⟨⟨0, Ne.symm h0⟩⟩
      obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j : {j : Fin 3 // j ≠ k} =>
        a - |x j.1|)
      rw [hm, ← hj]
      have := hxF.2 j.1 j.2
      have : |x j.1| < a := abs_lt.2 this
      linarith
    have hm_le : ∀ j, j ≠ k → m ≤ a - |x j| := fun j hj =>
      ciInf_le (Set.finite_range _).bddBelow (⟨j, hj⟩ : {j : Fin 3 // j ≠ k})
    set r : ℝ := min r₀ m
    have hr : 0 < r := lt_min hr₀ hm_pos
    have hball_face : ∀ y ∈ ball x r, y k = c → y ∈ F := fun y hy hyk => by
      refine ⟨hyk, fun j hj => abs_lt.1 ?_⟩
      have h1 := abs_coord_sub_le_dist y x j
      have h2 : dist y x < r := hy
      have h3 : r ≤ m := min_le_right _ _
      have h4 := hm_le j hj
      have : |y j| ≤ |y j - x j| + |x j| := by
        calc |y j| = |(y j - x j) + x j| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith
    have hrr : ball x r ⊆ ball x r₀ := ball_subset_ball (min_le_left _ _)
    -- a good point of `u` close to `x`
    obtain ⟨x', hx'u, hx'x⟩ := Metric.mem_closure_iff.1 hxc (r / 2) (by positivity)
    obtain ⟨δ, hδ, hx'⟩ := hx'u
    set q' := projk k c x'
    have hq'k : q' k = c := by simp [q', projk_apply]
    have hq'x : dist q' x < r / 2 := by
      have := dist_projk_le k c x' x
      rw [projk_of_plane hxF.1] at this
      rw [dist_comm] at hx'x
      linarith
    set δ' := min δ (r / 2)
    have hδ' : 0 < δ' := lt_min hδ (by positivity)
    have hq'B : ball q' δ' ⊆ ball x r := fun y hy => by
      rw [mem_ball] at hy ⊢
      have : δ' ≤ r / 2 := min_le_right _ _
      linarith [dist_triangle y q' x]
    -- the lift difference
    set V : E3 → ℝ := fun y => liftV k c α₁ l₁ h₁ y - liftV k c α₂ l₂ h₂ y with hVdef
    have hV : ContDiff ℝ ∞ V := (contDiff_liftV k c α₁ l₁ hh₁).sub (contDiff_liftV k c α₂ l₂ hh₂)
    have hVharm : ∀ y ∈ ball x r, Δ V y = 0 := fun y hy => by
      have hyr := hrr hy
      rw [show V = liftV k c α₁ l₁ h₁ - liftV k c α₂ l₂ h₂ from rfl,
        ((contDiff_liftV k c α₁ l₁ hh₁).contDiffAt.of_le (by simp)).laplacian_sub
          ((contDiff_liftV k c α₂ l₂ hh₂).contDiffAt.of_le (by simp)),
        laplacian_liftV_eq_zero k c α₁ l₁ hh₁ isOpen_ball hΔ₁ hyr,
        laplacian_liftV_eq_zero k c α₂ l₂ hh₂ isOpen_ball hΔ₂ hyr, sub_zero]
    have hVφ : ∀ y ∈ ball x r, y k = c → V y = φ y := fun y hy hyk => by
      rw [hφ y (hrr hy) (hball_face y hy hyk), hVdef]
      simp only [liftV_of_plane hyk]
    have hV0 : ∀ y ∈ ball q' δ', y k = c → V y = 0 := fun y hy hyk => by
      rw [hVφ y (hq'B hy) hyk]
      exact hx' y (hball_face y (hq'B hy) hyk) (lt_of_lt_of_le hy (min_le_left _ _))
    have hV1 : ∀ y ∈ ball q' δ', y k = c → pd V k y = 0 := fun y hy hyk => by
      have hyr := hrr (hq'B hy)
      rw [show V = fun y => liftV k c α₁ l₁ h₁ y - liftV k c α₂ l₂ h₂ y from rfl,
        pd_sub ((contDiff_liftV k c α₁ l₁ hh₁).differentiable (by simp) y)
          ((contDiff_liftV k c α₂ l₂ hh₂).differentiable (by simp) y),
        pd_liftV_of_plane k c α₁ l₁ hh₁ isOpen_ball hz₁ hΔ₁ hyr hyk,
        pd_liftV_of_plane k c α₂ l₂ hh₂ isOpen_ball hz₂ hΔ₂ hyr hyk, sub_zero]
    have hVzero := eq_zero_of_cauchy_patch hV isOpen_ball (convex_ball x r).isPreconnected
      hVharm hδ' hq'k hq'B hV0 hV1
    refine ⟨r, hr, fun z hz hzd => ?_⟩
    rw [projk_of_plane hxF.1] at hzd
    rw [← hVφ z hzd hz.1]
    exact hVzero z hzd
  intro x hx
  obtain ⟨δ, hδ, h⟩ := hsub hx
  exact h x hx (by rw [projk_of_plane hx.1, dist_self]; exact hδ)

/-! ### Bridge from the face-ball representatives of piece P1 -/

open MathlibExt.Analysis.PDE.CoordReflectWeyl in
/-- A continuous function equal a.e. on a ball centred on the plane `{x_k = c}` to an odd
reflection `oddRefl k c u` vanishes on the plane inside the ball. This is the form in which
`FaceReflectionWeyl3D.exists_smooth_harmonic_rep_face_ball` (piece P1) returns its smooth
representative, so its output meets the vanishing hypothesis of `face_continuation`. -/
theorem eq_zero_on_plane_of_ae_oddRefl {U u : E3 → ℝ} (hU : Continuous U) {k : Fin 3} {c : ℝ}
    {p : E3} (hp : p k = c) {r : ℝ}
    (hae : ∀ᵐ x ∂(volume.restrict (ball p r)), U x = oddRefl k c u x) :
    ∀ x ∈ ball p r, x k = c → U x = 0 := by
  set ρ := coordReflect k c
  have hρp : ρ p = p := coordReflect_eq_self_iff.2 hp
  have hpre : ρ ⁻¹' ball p r = ball p r := by
    ext x
    simp only [mem_preimage, mem_ball]
    rw [← hρp, dist_coordReflect, hρp]
  have hmp := (measurePreserving_coordReflect k c).restrict_preimage
    (measurableSet_ball (x := p) (ε := r))
  rw [hpre] at hmp
  have hae' : ∀ᵐ x ∂(volume.restrict (ball p r)), U (ρ x) = oddRefl k c u (ρ x) :=
    hmp.quasiMeasurePreserving.ae hae
  have hodd : ∀ᵐ x ∂(volume.restrict (ball p r)), U (ρ x) = - U x := by
    filter_upwards [hae, hae'] with x h1 h2
    rw [h2, oddRefl_comp, h1]
  have heq := Measure.eqOn_open_of_ae_eq hodd isOpen_ball
    (hU.comp (continuous_coordReflect k c)).continuousOn hU.neg.continuousOn
  intro x hx hxk
  have := heq hx
  dsimp only at this
  rw [show ρ x = x from coordReflect_eq_self_iff.2 hxk] at this
  linarith

end MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D
