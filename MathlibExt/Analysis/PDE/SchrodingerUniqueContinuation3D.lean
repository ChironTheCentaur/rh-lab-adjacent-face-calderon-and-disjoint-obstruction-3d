/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.SchrodingerCarleman3D
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Convex.Topology

import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Unique continuation for `Δw = q w` in `ℝ³`

Weak unique continuation for the Schrödinger equation with a continuous potential: a `C²`
solution of `Δw = q w` on a connected open set `Ω ⊆ ℝ³` that vanishes on a ball vanishes on `Ω`
(`unique_continuation`). The cube form `cube_unique_continuation` is the statement
`CubeSchrodingerUCP3D L` used by the tiny-patch Calderón line, on the half-open cube
`(-L/2, L/2]³` (`cubeBox L`, the same set as `boxSetND (EuclideanSpace.basisFun (Fin 3) ℝ) L`).

## Route

1. `step`: if `w = 0` on `B(p, r)` and `|Δw| ≤ M |w|` on `B̄(p, √(4/3) r)`, then `w = 0` on
   `B(p, √(9/8) r)`. Apply the Carleman estimate of `SchrodingerCarleman3D` (with `a² = r²`,
   `b² = 4r²/3`, `c² = 7r²/5`) to `χ w`, `χ` a radial cutoff equal to `1` for `s ≤ 6r²/5`. The
   weight is decreasing in `s`, so the cutoff error lives where the weight is at most
   `e^{2τφ(6r²/5)}`, while on `s < 9r²/8` it is at least `e^{2τφ(9r²/8)}`; letting `τ → ∞`
   forces `∫_{s < 9r²/8} |w|² = 0`.
2. `grow`: iterating the step fills any ball whose double lies in the region where the bound
   holds.
3. `unique_continuation`: the interior of the zero set is open, meets `Ω`, and is closed in `Ω`
   (local boundedness of the continuous `q` plus `grow`).
4. `cube_unique_continuation`: the open cube is convex; the ball forces its centre into the open
   cube; the closed faces follow by continuity.

## Scope

`w` is `C²` on all of `ℝ³` and complex-valued; `q` is continuous on `Ω`. Only the pointwise
bound `|Δw| ≤ M |w|` on compact subsets of `Ω` is used.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory InnerProductSpace Laplacian Filter Topology Metric
open MathlibExt.Analysis.PDE.SchrodingerCarleman3D

namespace MathlibExt.Analysis.PDE.SchrodingerUniqueContinuation3D

/-- Smooth radial cutoff: `1` for `‖x - p‖² ≤ s2`, `0` for `‖x - p‖² ≥ b2`. -/
def cutoff (p : E3) (s2 b2 : ℝ) (x : E3) : ℝ :=
  Real.smoothTransition ((b2 - ‖x - p‖ ^ 2) / (b2 - s2))

theorem contDiff_cutoff (p : E3) (s2 b2 : ℝ) : ContDiff ℝ 2 (cutoff p s2 b2) := by
  unfold cutoff
  have h1 : ContDiff ℝ 2 fun x : E3 => ‖x - p‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub h1).div_const _)

theorem cutoff_eq_one {p : E3} {s2 b2 : ℝ} (h : s2 < b2) {x : E3} (hx : ‖x - p‖ ^ 2 ≤ s2) :
    cutoff p s2 b2 x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by linarith)]; linarith

theorem cutoff_eq_zero {p : E3} {s2 b2 : ℝ} (h : s2 < b2) {x : E3} (hx : b2 ≤ ‖x - p‖ ^ 2) :
    cutoff p s2 b2 x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- `φ(s) = s² - 2 c2 s` is antitone on `[0, c2]`. -/
theorem phi_anti {c2 s t : ℝ} (hst : s ≤ t) (htc : s + t ≤ 2 * c2) :
    t ^ 2 - 2 * c2 * t ≤ s ^ 2 - 2 * c2 * s := by nlinarith

theorem Ex_sq (p : E3) (c2 τ : ℝ) (x : E3) :
    Ex p c2 τ x ^ 2 = Real.exp (2 * τ * ((‖x - p‖ ^ 2) ^ 2 - 2 * c2 * ‖x - p‖ ^ 2)) := by
  rw [Ex, phiW, s_yx_eq, ← Real.exp_nat_mul]; push_cast; ring_nf

theorem laplacian_complex_eq {v : E3 → ℂ} (hv : ContDiff ℝ 2 v) (x : E3) :
    Δ v x = ((Δ (Complex.reCLM ∘ v) x : ℝ) : ℂ) +
      ((Δ (Complex.imCLM ∘ v) x : ℝ) : ℂ) * Complex.I := by
  rw [(hv.contDiffAt).laplacian_CLM_comp_left (l := Complex.reCLM),
    (hv.contDiffAt).laplacian_CLM_comp_left (l := Complex.imCLM)]
  apply Complex.ext <;> simp

theorem laplacian_continuous_complex {v : E3 → ℂ} (hv : ContDiff ℝ 2 v) : Continuous (Δ v) := by
  have h1 := laplacian_continuous (Complex.reCLM.contDiff.comp hv)
  have h2 := laplacian_continuous (Complex.imCLM.contDiff.comp hv)
  rw [show Δ v = fun x => ((Δ (Complex.reCLM ∘ v) x : ℝ) : ℂ) +
    ((Δ (Complex.imCLM ∘ v) x : ℝ) : ℂ) * Complex.I from funext (laplacian_complex_eq hv)]
  fun_prop

theorem eventually_exp_le {K : ℝ → ℝ} {A c2 M : ℝ} (hA : 0 < A)
    (hK : ∀ τ, K τ = 64 * τ ^ 3 * A - 64 * τ ^ 2 * c2 ^ 2 - 120 * τ) :
    ∀ᶠ τ in atTop, M ^ 2 + 1 ≤ K τ := by
  set B := 64 * c2 ^ 2 + 120 + M ^ 2 + 1
  filter_upwards [eventually_ge_atTop (max 1 (B / (64 * A)))] with τ hτ
  have h1 : 1 ≤ τ := le_trans (le_max_left _ _) hτ
  have h2 : B / (64 * A) ≤ τ := le_trans (le_max_right _ _) hτ
  have h3 : B ≤ 64 * A * τ := by rwa [div_le_iff₀ (by positivity), mul_comm] at h2
  rw [hK]
  have ht2 : 1 ≤ τ ^ 2 := one_le_pow₀ h1
  have hτt : τ ≤ τ ^ 2 := by nlinarith
  have : τ ^ 2 * B ≤ τ ^ 2 * (64 * A * τ) := mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith [sq_nonneg c2, sq_nonneg M]

/-- **Growing-ball step.** If `w` is `C²`, vanishes on `B(p, r)`, and `|Δw| ≤ M |w|` on the closed
ball of radius `√(4/3) r`, then `w` vanishes on the ball of radius `√(9/8) r`. -/
theorem step {w : E3 → ℂ} (hw : ContDiff ℝ 2 w) {p : E3} {r M : ℝ} (hr : 0 < r)
    (hzero : ∀ x, ‖x - p‖ < r → w x = 0)
    (hbd : ∀ x, ‖x - p‖ ^ 2 ≤ 4 / 3 * r ^ 2 → ‖Δ w x‖ ≤ M * ‖w x‖) :
    ∀ x, ‖x - p‖ ^ 2 < 9 / 8 * r ^ 2 → w x = 0 := by
  have hR0 : 0 < r ^ 2 := by positivity
  set s2 : ℝ := 6 / 5 * r ^ 2 with hs2
  set b2 : ℝ := 4 / 3 * r ^ 2 with hb2
  set c2 : ℝ := 7 / 5 * r ^ 2 with hc2
  set sG : ℝ := 9 / 8 * r ^ 2 with hsG
  have hsb : s2 < b2 := by rw [hs2, hb2]; linarith
  set χ := cutoff p s2 b2 with hχ
  set v : E3 → ℂ := fun x => (χ x : ℂ) * w x with hvdef
  have hv : ContDiff ℝ 2 v := (Complex.ofRealCLM.contDiff.comp (contDiff_cutoff p s2 b2)).mul hw
  have hnsq : Continuous fun x : E3 => ‖x - p‖ ^ 2 := by fun_prop
  -- support of `v`
  have hsupp : ∀ x, v x ≠ 0 → r ^ 2 ≤ ‖x - p‖ ^ 2 ∧ ‖x - p‖ ^ 2 ≤ b2 := by
    intro x hx
    refine ⟨?_, ?_⟩
    · by_contra h
      have : ‖x - p‖ < r := by
        by_contra h'; push Not at h' h
        exact absurd (pow_le_pow_left₀ hr.le h' 2) (not_le.mpr h)
      exact hx (by simp [hvdef, hzero x this])
    · by_contra h
      push Not at h
      exact hx (by simp [hvdef, hχ, cutoff_eq_zero hsb h.le])
  have hout : ∀ x, x ∉ Metric.closedBall p (2 * r) → b2 < ‖x - p‖ ^ 2 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
    have : (2 * r) ^ 2 < ‖x - p‖ ^ 2 := pow_lt_pow_left₀ hx (by positivity) (by norm_num)
    rw [hb2]; nlinarith
  have hvcs : HasCompactSupport v := HasCompactSupport.intro (isCompact_closedBall p (2 * r))
    fun x hx => by
      by_contra h
      exact absurd (hsupp x h).2 (not_le.mpr (hout x hx))
  have htsupp : tsupport v ⊆ {x | ‖x - p‖ ^ 2 ≤ b2} :=
    closure_minimal (fun x hx => (hsupp x hx).2) (isClosed_le hnsq continuous_const)
  have hlapz : ∀ x, b2 < ‖x - p‖ ^ 2 → Δ v x = 0 := fun x hx =>
    laplacian_eq_zero_of_notMem fun h => absurd (htsupp h) (not_le.mpr hx)
  -- near `s < s2`, `v = w`
  have hlapeq : ∀ x, ‖x - p‖ ^ 2 < s2 → Δ v x = Δ w x := by
    intro x hx
    have h : v =ᶠ[𝓝 x] w := by
      filter_upwards [(isOpen_lt hnsq continuous_const).mem_nhds hx] with y hy
      simp [hvdef, hχ, cutoff_eq_one hsb (le_of_lt hy)]
    exact (laplacian_congr_nhds h).eq_of_nhds
  -- bound on `Δ v`
  have hlvc := laplacian_continuous_complex hv
  have hlvcs : HasCompactSupport (Δ v) :=
    hvcs.mono' fun x hx => by by_contra h; exact hx (laplacian_eq_zero_of_notMem h)
  obtain ⟨C, hC⟩ := hlvc.norm.bounded_above_of_compact_support hlvcs.norm
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC p)
  set g : E3 → ℝ := (Metric.closedBall p (2 * r)).indicator fun _ => (1 : ℝ) with hgdef
  have hg : Integrable g :=
    (integrableOn_const (measure_closedBall_lt_top (x := p) (r := 2 * r)).ne).integrable_indicator
      measurableSet_closedBall
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    rw [hgdef]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
  set D : ℝ := C ^ 2 * ∫ x, g x with hD
  set φ2 : ℝ := s2 ^ 2 - 2 * c2 * s2 with hφ2
  set φG : ℝ := sG ^ 2 - 2 * c2 * sG with hφG
  have hint : ∀ F : E3 → ℝ, Continuous F → (∀ x, b2 < ‖x - p‖ ^ 2 → F x = 0) → Integrable F :=
    fun F hF h0 => hF.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall p (2 * r)) fun x hx => h0 x (hout x hx))
  have hvc : Continuous v := hv.continuous
  set G : Set E3 := {x | ‖x - p‖ ^ 2 < sG} with hGdef
  have hGo : IsOpen G := isOpen_lt hnsq continuous_const
  have hGsub : G ⊆ Metric.closedBall p (2 * r) := fun x hx => by
    by_contra h; have := hout x h; simp only [hGdef, Set.mem_ofPred_eq] at hx
    rw [hsG] at hx; rw [hb2] at this; linarith
  have hwc : Continuous w := hw.continuous
  have hIi : IntegrableOn (fun x => ‖w x‖ ^ 2) G :=
    ((by fun_prop : Continuous fun x => ‖w x‖ ^ 2).locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall p (2 * r))).mono_set hGsub
  set I : ℝ := ∫ x in G, ‖w x‖ ^ 2 with hI
  have hvG : ∀ x ∈ G, v x = w x := fun x hx => by
    have : ‖x - p‖ ^ 2 ≤ s2 := by
      simp only [hGdef, Set.mem_ofPred_eq] at hx; rw [hsG] at hx; rw [hs2]; linarith
    simp [hvdef, hχ, cutoff_eq_one hsb this]
  have main : ∀ τ : ℝ, 0 ≤ τ →
      carlemanK (r ^ 2) b2 c2 τ * ∫ x, Ex p c2 τ x ^ 2 * ‖v x‖ ^ 2 ≤
        M ^ 2 * (∫ x, Ex p c2 τ x ^ 2 * ‖v x‖ ^ 2) + Real.exp (2 * τ * φ2) * D := by
    intro τ hτ
    have hE := continuous_Ex p c2 τ
    have hcar := carleman_complex (c2 := c2) (τ := τ) (p := p) hv hvcs (by rw [hc2]; linarith)
      (by rw [hb2, hc2]; linarith) hτ hsupp
    have i1 : Integrable fun x => Ex p c2 τ x ^ 2 * ‖v x‖ ^ 2 :=
      hint _ (by fun_prop) fun x hx => by
        have : v x = 0 := by by_contra h; exact absurd (hsupp x h).2 (not_le.mpr hx)
        simp [this]
    have i2 : Integrable fun x => Ex p c2 τ x ^ 2 * ‖Δ v x‖ ^ 2 :=
      hint _ (by fun_prop) fun x hx => by simp [hlapz x hx]
    have P : ∀ x, Ex p c2 τ x ^ 2 * ‖Δ v x‖ ^ 2 ≤
        M ^ 2 * (Ex p c2 τ x ^ 2 * ‖v x‖ ^ 2) + Real.exp (2 * τ * φ2) * (C ^ 2 * g x) := by
      intro x
      have hEx : 0 ≤ Ex p c2 τ x ^ 2 := sq_nonneg _
      have hT : 0 ≤ Real.exp (2 * τ * φ2) * (C ^ 2 * g x) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) (hg0 x))
      by_cases h1 : ‖x - p‖ ^ 2 < s2
      · rw [hlapeq x h1]
        have hvx : v x = w x := by simp [hvdef, hχ, cutoff_eq_one hsb h1.le]
        have hb := hbd x (by linarith)
        have hsq : ‖Δ w x‖ ^ 2 ≤ M ^ 2 * ‖w x‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb 2
        rw [hvx]
        nlinarith [mul_le_mul_of_nonneg_left hsq hEx]
      · by_cases h2 : b2 < ‖x - p‖ ^ 2
        · rw [hlapz x h2]; simp only [norm_zero]
          nlinarith [mul_nonneg hEx (sq_nonneg ‖v x‖), sq_nonneg M]
        · push Not at h1 h2
          have hgx : g x = 1 := by
            rw [hgdef, Set.indicator_of_mem]
            by_contra h; exact absurd (hout x h) (not_lt.mpr h2)
          have hEle : Ex p c2 τ x ^ 2 ≤ Real.exp (2 * τ * φ2) := by
            rw [Ex_sq]; apply Real.exp_le_exp.mpr
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            exact phi_anti h1 (by rw [hs2, hc2]; rw [hb2] at h2; linarith)
          have hCx : ‖Δ v x‖ ^ 2 ≤ C ^ 2 := by
            have := hC x; rw [norm_norm] at this
            exact pow_le_pow_left₀ (norm_nonneg _) this 2
          rw [hgx, mul_one]
          have := mul_le_mul hEle hCx (sq_nonneg _) (Real.exp_pos _).le
          nlinarith [mul_nonneg hEx (sq_nonneg ‖v x‖), sq_nonneg M]
    have hm := integral_mono i2 ((i1.const_mul (M ^ 2)).add ((hg.const_mul (C ^ 2)).const_mul
      (Real.exp (2 * τ * φ2)))) P
    simp only [Pi.add_apply] at hm
    rw [integral_add (i1.const_mul _) ((hg.const_mul _).const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul] at hm
    rw [hD]; linarith
  have lower : ∀ τ : ℝ, 0 ≤ τ →
      Real.exp (2 * τ * φG) * I ≤ ∫ x, Ex p c2 τ x ^ 2 * ‖v x‖ ^ 2 := by
    intro τ hτ
    have hE := continuous_Ex p c2 τ
    have i1 : Integrable fun x => Ex p c2 τ x ^ 2 * ‖v x‖ ^ 2 :=
      hint _ (by fun_prop) fun x hx => by
        have : v x = 0 := by by_contra h; exact absurd (hsupp x h).2 (not_le.mpr hx)
        simp [this]
    calc Real.exp (2 * τ * φG) * I = ∫ x in G, Real.exp (2 * τ * φG) * ‖w x‖ ^ 2 := by
          rw [hI, integral_const_mul]
      _ ≤ ∫ x in G, Ex p c2 τ x ^ 2 * ‖v x‖ ^ 2 := by
          apply setIntegral_mono_on (hIi.const_mul _) i1.integrableOn hGo.measurableSet
          intro x hx
          rw [hvG x hx]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          rw [Ex_sq]; apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          simp only [hGdef, Set.mem_ofPred_eq] at hx
          exact phi_anti hx.le (by rw [hsG] at hx ⊢; rw [hc2]; linarith)
      _ ≤ ∫ x, Ex p c2 τ x ^ 2 * ‖v x‖ ^ 2 :=
          setIntegral_le_integral i1 (Eventually.of_forall fun x => by positivity)
  have hφ : φ2 - φG < 0 := by rw [hφ2, hφG, hs2, hsG, hc2]; nlinarith
  have hA : 0 < r ^ 2 * (c2 - b2) ^ 2 * (12 * r ^ 2 - 8 * c2) := by
    rw [hc2, hb2]
    have : 0 < 7 / 5 * r ^ 2 - 4 / 3 * r ^ 2 := by linarith
    have : 0 < 12 * r ^ 2 - 8 * (7 / 5 * r ^ 2) := by linarith
    positivity
  have hev := eventually_exp_le (M := M) (c2 := c2) hA (K := fun τ => carlemanK (r ^ 2) b2 c2 τ)
    (fun τ => rfl)
  have ev : ∀ᶠ τ in atTop, I ≤ Real.exp (2 * τ * (φ2 - φG)) * D := by
    filter_upwards [hev, eventually_ge_atTop 0] with τ hK hτ
    have hX0 : 0 ≤ ∫ x, Ex p c2 τ x ^ 2 * ‖v x‖ ^ 2 :=
      integral_nonneg fun x => by positivity
    have h1 := main τ hτ
    have h2 := lower τ hτ
    have hX : ∫ x, Ex p c2 τ x ^ 2 * ‖v x‖ ^ 2 ≤ Real.exp (2 * τ * φ2) * D := by
      nlinarith [mul_le_mul_of_nonneg_right hK hX0]
    have he : Real.exp (2 * τ * φG) * Real.exp (2 * τ * (φ2 - φG)) = Real.exp (2 * τ * φ2) := by
      rw [← Real.exp_add]; ring_nf
    have hpos := Real.exp_pos (2 * τ * φG)
    refine le_of_mul_le_mul_left ?_ hpos
    calc Real.exp (2 * τ * φG) * I ≤ Real.exp (2 * τ * φ2) * D := h2.trans hX
      _ = Real.exp (2 * τ * φG) * (Real.exp (2 * τ * (φ2 - φG)) * D) := by rw [← he]; ring
  have tend : Tendsto (fun τ : ℝ => Real.exp (2 * τ * (φ2 - φG)) * D) atTop (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => τ * (2 * (φ2 - φG))) atTop atBot :=
      tendsto_id.atTop_mul_const_of_neg (by linarith)
    have h2 := (Real.tendsto_exp_atBot.comp h1).mul_const D
    simp only [zero_mul] at h2
    convert h2 using 2 with τ; simp only [Function.comp]; ring_nf
  have hIle : I ≤ 0 := ge_of_tendsto tend ev
  have hI0 : I = 0 :=
    le_antisymm hIle (setIntegral_nonneg hGo.measurableSet fun x _ => by positivity)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => by positivity) hIi).1 hI0
  have hcont : Continuous fun x => ‖w x‖ ^ 2 := by fun_prop
  have heq := Measure.eqOn_open_of_ae_eq (g := fun _ => (0 : ℝ)) hae hGo hcont.continuousOn
    continuousOn_const
  intro x hx
  have := heq hx
  simpa using this

/-- Ball form of the step: zero on `B(p, r)`, `|Δw| ≤ M|w|` on `B̄(p, 6r/5)` ⇒ zero on
`B(p, 21r/20)`. -/
theorem step_ball {w : E3 → ℂ} (hw : ContDiff ℝ 2 w) {p : E3} {r M : ℝ} (hr : 0 < r)
    (hzero : ∀ x ∈ ball p r, w x = 0)
    (hbd : ∀ x ∈ closedBall p (6 / 5 * r), ‖Δ w x‖ ≤ M * ‖w x‖) :
    ∀ x ∈ ball p (21 / 20 * r), w x = 0 := by
  have := step hw (p := p) (M := M) hr (fun x hx => hzero x (by rwa [mem_ball, dist_eq_norm]))
    (fun x hx => hbd x (by
      rw [mem_closedBall, dist_eq_norm]
      have h1 : ‖x - p‖ ^ 2 ≤ (6 / 5 * r) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h1))
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  apply this x
  have : ‖x - p‖ ^ 2 < (21 / 20 * r) ^ 2 := pow_lt_pow_left₀ hx (norm_nonneg _) (by norm_num)
  nlinarith

/-- Iterating the step: zero on a small ball `B(p, ρ0)`, `ρ0 ≤ T`, and the bound on `B̄(p, 2T)`
give zero on `B(p, T)`. -/
theorem grow {w : E3 → ℂ} (hw : ContDiff ℝ 2 w) {p : E3} {ρ0 T M : ℝ} (hρ0 : 0 < ρ0)
    (hρT : ρ0 ≤ T) (hzero : ∀ x ∈ ball p ρ0, w x = 0)
    (hbd : ∀ x ∈ closedBall p (2 * T), ‖Δ w x‖ ≤ M * ‖w x‖) :
    ∀ x ∈ ball p T, w x = 0 := by
  have hT : 0 < T := lt_of_lt_of_le hρ0 hρT
  have key : ∀ n : ℕ, ∀ x ∈ ball p (min T (ρ0 * (21 / 20) ^ n)), w x = 0 := by
    intro n
    induction n with
    | zero => intro x hx; exact hzero x (ball_subset_ball (by simp) hx)
    | succ n ih =>
      set ρ := min T (ρ0 * (21 / 20) ^ n) with hρ
      have hρpos : 0 < ρ := lt_min hT (by positivity)
      have hs := step_ball hw hρpos ih (fun x hx => hbd x (closedBall_subset_closedBall
        (by have := min_le_left T (ρ0 * (21 / 20) ^ n); linarith) hx))
      intro x hx
      apply hs x (ball_subset_ball _ hx)
      rcases min_choice T (ρ0 * (21 / 20) ^ n) with h | h
      · rw [hρ, h]; exact (min_le_left _ _).trans (by linarith)
      · rw [hρ, h, pow_succ]
        exact (min_le_right _ _).trans
          (by nlinarith [pow_pos (show (0:ℝ) < 21/20 by norm_num) n])
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / ρ0) (show (1 : ℝ) < 21 / 20 by norm_num)
  have : T ≤ ρ0 * (21 / 20) ^ n := by
    rw [div_lt_iff₀ hρ0] at hn; linarith
  intro x hx
  exact key n x (by rwa [min_eq_left this])

/-- **Unique continuation** for `Δw = q w`, `q` continuous, on a connected open set of `ℝ³`:
a `C²` solution vanishing on a ball vanishes everywhere. -/
theorem unique_continuation {Ω : Set E3} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {w q : E3 → ℂ} (hw : ContDiff ℝ 2 w) (hq : ContinuousOn q Ω)
    (heq : ∀ x ∈ Ω, Δ w x = q x * w x) {x₀ : E3} {r : ℝ} (hr : 0 < r) (hball : ball x₀ r ⊆ Ω)
    (hz : ∀ x ∈ ball x₀ r, w x = 0) : ∀ x ∈ Ω, w x = 0 := by
  set u := interior {x | w x = 0}
  have hsub : Ω ⊆ u := by
    refine hconn.subset_of_closure_inter_subset isOpen_interior
      ⟨x₀, hball (mem_ball_self hr), ?_⟩ ?_
    · exact mem_interior.2 ⟨ball x₀ r, hz, isOpen_ball, mem_ball_self hr⟩
    · rintro x ⟨hxc, hxΩ⟩
      obtain ⟨δ, hδ, hδΩ⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
      set T := δ / 4 with hTdef
      have hT : 0 < T := by positivity
      have hK : closedBall x (3 * T) ⊆ Ω :=
        (closedBall_subset_ball (by rw [hTdef]; linarith)).trans hδΩ
      obtain ⟨M, hM⟩ := (isCompact_closedBall x (3 * T)).exists_bound_of_continuousOn (hq.mono hK)
      obtain ⟨y, hyu, hyx⟩ := Metric.mem_closure_iff.1 hxc T hT
      obtain ⟨ρ, hρ, hρu⟩ := Metric.isOpen_iff.1 isOpen_interior y hyu
      have hzy : ∀ z ∈ ball y (min ρ T), w z = 0 := fun z hz =>
        interior_subset (hρu (ball_subset_ball (min_le_left _ _) hz))
      have hg := grow hw (lt_min hρ hT) (min_le_right _ _) hzy (M := M) (fun z hz => by
        have hzK : z ∈ closedBall x (3 * T) := by
          rw [mem_closedBall] at hz ⊢
          have := dist_triangle z y x; rw [dist_comm] at hyx; linarith
        rw [heq z (hK hzK), norm_mul]
        exact mul_le_mul_of_nonneg_right (hM z hzK) (norm_nonneg _))
      exact mem_interior.2 ⟨ball y T, hg, isOpen_ball, by rw [mem_ball]; exact hyx⟩
  intro x hx
  exact interior_subset (hsub hx)

/-- The half-open centred cube `{x | ∀ j, ⟪e j, x⟫ ∈ (-L/2, L/2]}`
(the same set as atlas-lean's `boxSetND (EuclideanSpace.basisFun (Fin 3) ℝ) L`). -/
def cubeBox (L : ℝ) : Set E3 :=
  {x | ∀ j : Fin 3, inner ℝ ((EuclideanSpace.basisFun (Fin 3) ℝ) j) x ∈ Set.Ioc (-L / 2) (L / 2)}

theorem mem_cubeBox {L : ℝ} {x : E3} :
    x ∈ cubeBox L ↔ ∀ j : Fin 3, x j ∈ Set.Ioc (-L / 2) (L / 2) := by
  simp [cubeBox, EuclideanSpace.inner_single_left]

/-- The open cube. -/
def openCube (L : ℝ) : Set E3 := {x | ∀ j : Fin 3, x j ∈ Set.Ioo (-L / 2) (L / 2)}

theorem isOpen_openCube (L : ℝ) : IsOpen (openCube L) := by
  have : openCube L = ⋂ j : Fin 3, (fun x : E3 => x j) ⁻¹' Set.Ioo (-L / 2) (L / 2) := by
    ext x; simp [openCube]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (by fun_prop)

theorem convex_openCube (L : ℝ) : Convex ℝ (openCube L) := by
  intro _x hx y hy a b ha hb hab j
  simpa using (convex_Ioo (-L / 2) (L / 2)) (hx j) (hy j) ha hb hab

theorem openCube_subset (L : ℝ) : openCube L ⊆ cubeBox L := fun _x hx => mem_cubeBox.2 fun j =>
  ⟨(hx j).1, (hx j).2.le⟩

theorem subset_closure_openCube {L : ℝ} : cubeBox L ⊆ closure (openCube L) := by
  intro x hx
  rw [mem_cubeBox] at hx
  have hL : 0 < L := by have := hx 0; linarith [this.1, this.2]
  rw [Metric.mem_closure_iff]
  intro ε hε
  set t : ℝ := min (1 / 2) (ε / (2 * (‖x‖ + 1))) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  refine ⟨(1 - t) • x, fun j => ?_, ?_⟩
  · have h := hx j
    simp only [PiLp.smul_apply, smul_eq_mul]
    constructor <;> nlinarith [h.1, h.2]
  · rw [dist_eq_norm, show x - (1 - t) • x = t • x by module, norm_smul, Real.norm_of_nonneg ht0.le]
    have h2 : t ≤ ε / (2 * (‖x‖ + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [norm_nonneg x]

theorem mem_openCube_of_ball_subset {L : ℝ} {x₀ : E3} {r : ℝ} (hr : 0 < r)
    (hball : ball x₀ r ⊆ cubeBox L) : x₀ ∈ openCube L := by
  intro j
  have h0 := mem_cubeBox.1 (hball (mem_ball_self hr)) j
  refine ⟨h0.1, lt_of_le_of_ne h0.2 fun heq => ?_⟩
  have hz : x₀ + (r / 2) • eb j ∈ ball x₀ r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    simp [eb, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ r / 2)]; linarith
  have := (mem_cubeBox.1 (hball hz) j).2
  simp [eb, heq] at this
  linarith

/-- **Unique continuation on the cube** (`CubeSchrodingerUCP3D`): for continuous `q` and
`C²` `w` with `Δw = q w` on the cube `(-L/2, L/2]³`, if `w` vanishes on a ball inside the cube
then `w` vanishes on the whole cube. -/
theorem cube_unique_continuation (L : ℝ) :
    ∀ (q w : E3 → ℂ), Continuous q → ContDiff ℝ 2 w →
      (∀ x ∈ cubeBox L, Δ w x = q x * w x) →
      ∀ (x₀ : E3) (r : ℝ), 0 < r → ball x₀ r ⊆ cubeBox L →
      (∀ x ∈ ball x₀ r, w x = 0) → ∀ x ∈ cubeBox L, w x = 0 := by
  intro q w hq hw heq x₀ r hr hball hz
  have hx₀ := mem_openCube_of_ball_subset hr hball
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 (isOpen_openCube L) x₀ hx₀
  have hΩ0 : ∀ x ∈ openCube L, w x = 0 :=
    unique_continuation (isOpen_openCube L) (convex_openCube L).isPreconnected hw hq.continuousOn
      (fun x hx => heq x (openCube_subset L hx)) (lt_min hr hε)
      ((ball_subset_ball (min_le_right _ _)).trans hεΩ)
      (fun x hx => hz x (ball_subset_ball (min_le_left _ _) hx))
  have hcl : closure (openCube L) ⊆ {x | w x = 0} :=
    closure_minimal hΩ0 (isClosed_eq hw.continuous continuous_const)
  exact fun x hx => hcl (subset_closure_openCube hx)

end MathlibExt.Analysis.PDE.SchrodingerUniqueContinuation3D
