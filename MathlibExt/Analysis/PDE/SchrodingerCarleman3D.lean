/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# A Carleman estimate for the Laplacian in `ℝ³`

For the polynomial radial weight `φ(x) = s² - 2 c² s`, `s = ‖x - p‖²`, and a `C²` function `w`
supported in the shell `a² ≤ s ≤ b²` with `2 c²/3 < a²` and `b² < c²`,
```
K(τ) ∫ e^{2τφ} |w|² ≤ ∫ e^{2τφ} |Δw|²,
K(τ) = 64 τ³ a² (c² - b²)² (12 a² - 8 c²) - 64 τ² c⁴ - 120 τ,
```
for every `τ ≥ 0` (real and complex-valued `w`). `K(τ) → ∞`, which is what unique
continuation needs.

## Route

Write `v = e^{τφ} w`, so `e^{τφ} Δw = A v + B v` with `A = Δ + τ²|∇φ|²` (symmetric part) and
`B = -2τ ∇φ·∇ - τ Δφ` (antisymmetric part). A pointwise identity (`Alg.identity`, checked by
`ring`) writes
```
e^{2τφ} (Δw)² = e^{2τφ} [(a + 8τc²W)² + b² + 4τ (8 (y·V)² + 4 s |V|²) + κ W²] + Σₖ ∂ₖ Gₖ
```
with `V = ∇w + τ w ∇φ`, `κ = 64 τ³ s (s - c²)² (12 s - 8 c²) - 64 τ² c⁴ - 120 τ` and an
explicit vector field `G`. The divergence integrates to zero (`integral_dG_eq_zero`, integration
by parts along each coordinate line), the brackets are nonnegative, and `κ ≥ K(τ)` on the shell.
No Fourier analysis and no mollification: `w ∈ C²` is enough.

## Main results

* `Alg.identity`: the pointwise Carleman identity.
* `hasDerivAt_Gfun`: the coordinate derivatives of the field `G`.
* `carleman`: the estimate for real `w`.
* `carleman_complex`: the estimate for complex `w`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory InnerProductSpace Laplacian

namespace MathlibExt.Analysis.PDE.SchrodingerCarleman3D

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Coordinate vector. -/
def eb (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- Partial derivative along `eb i`. -/
def pd (f : E3 → ℝ) (i : Fin 3) (x : E3) : ℝ := fderiv ℝ f x (eb i)

theorem pd_pd_eq {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 3) (x : E3) :
    pd (pd f i) j x = fderiv ℝ (fderiv ℝ f) x (eb j) (eb i) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  unfold pd
  rw [fderiv_clm_apply h1 (differentiableAt_const _)]
  simp

theorem pd_pd_symm {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 3) (x : E3) :
    pd (pd f i) j x = pd (pd f j) i x := by
  rw [pd_pd_eq hf, pd_pd_eq hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem laplacian_eq_sum_pd {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (x : E3) :
    Δ f x = ∑ i, pd (pd f i) i x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, pd_pd_eq hf]
  simp [eb]

namespace Alg

/-- `δ`. -/
def dl (j k : Fin 3) : ℝ := if j = k then 1 else 0

section
variable (τ c2 E W : ℝ) (y W1 : Fin 3 → ℝ) (W2 : Fin 3 → Fin 3 → ℝ)

def s : ℝ := ∑ i, y i ^ 2
def phi_ (i : Fin 3) : ℝ := 4 * (s y - c2) * y i
def lphi : ℝ := 20 * s y - 12 * c2
def FF : ℝ := 16 * (s y - c2) ^ 2 * s y
def V (i : Fin 3) : ℝ := W1 i + τ * phi_ c2 y i * W
def S : ℝ := ∑ j, phi_ c2 y j * V τ c2 W y W1 j
def T : ℝ := ∑ j, V τ c2 W y W1 j ^ 2
def g (k : Fin 3) : ℝ :=
  -4 * τ * V τ c2 W y W1 k * S τ c2 W y W1 + 2 * τ * phi_ c2 y k * T τ c2 W y W1
  - 2 * τ * lphi c2 y * W * V τ c2 W y W1 k + 40 * τ * y k * W ^ 2
  - 2 * τ ^ 3 * FF c2 y * phi_ c2 y k * W ^ 2 - 16 * τ * c2 * W * V τ c2 W y W1 k
/-- derivative of `y` along `k` is `dl · k`; of `s` is `2 y k`. -/
def dphi (k j : Fin 3) : ℝ := 8 * y k * y j + 4 * (s y - c2) * dl j k
def dV (k j : Fin 3) : ℝ := W2 j k + τ * (dphi c2 y k j * W + phi_ c2 y j * W1 k)
def dS (k : Fin 3) : ℝ :=
  ∑ j, (dphi c2 y k j * V τ c2 W y W1 j + phi_ c2 y j * dV τ c2 W y W1 W2 k j)
def dT (k : Fin 3) : ℝ := ∑ j, 2 * V τ c2 W y W1 j * dV τ c2 W y W1 W2 k j
def dF (k : Fin 3) : ℝ := 16 * (2 * (s y - c2) * (2 * y k) * s y + (s y - c2) ^ 2 * (2 * y k))
def dg (k : Fin 3) : ℝ :=
  -4 * τ * (dV τ c2 W y W1 W2 k k * S τ c2 W y W1 + V τ c2 W y W1 k * dS τ c2 W y W1 W2 k)
  + 2 * τ * (dphi c2 y k k * T τ c2 W y W1 + phi_ c2 y k * dT τ c2 W y W1 W2 k)
  - 2 * τ * (40 * y k * W * V τ c2 W y W1 k + lphi c2 y * W1 k * V τ c2 W y W1 k
      + lphi c2 y * W * dV τ c2 W y W1 W2 k k)
  + 40 * τ * (W ^ 2 + y k * (2 * W * W1 k))
  - 2 * τ ^ 3 * (dF c2 y k * phi_ c2 y k * W ^ 2 + FF c2 y * dphi c2 y k k * W ^ 2
      + FF c2 y * phi_ c2 y k * (2 * W * W1 k))
  - 16 * τ * c2 * (W1 k * V τ c2 W y W1 k + W * dV τ c2 W y W1 W2 k k)
def dG (k : Fin 3) : ℝ :=
  E ^ 2 * (2 * τ * phi_ c2 y k * g τ c2 W y W1 k + dg τ c2 W y W1 W2 k)
def lapW : ℝ := ∑ i, W2 i i
def aa : ℝ :=
  lapW W2 + 2 * τ * (∑ i, phi_ c2 y i * W1 i) + (τ * lphi c2 y + 2 * τ ^ 2 * FF c2 y) * W
def bb : ℝ := -2 * τ * S τ c2 W y W1 - τ * lphi c2 y * W
def quad : ℝ := 8 * (∑ i, y i * V τ c2 W y W1 i) ^ 2 + 4 * s y * T τ c2 W y W1
def kap : ℝ :=
  64 * τ ^ 3 * s y * (s y - c2) ^ 2 * (12 * s y - 8 * c2) - 64 * τ ^ 2 * c2 ^ 2 - 120 * τ
end

theorem identity (τ c2 E W : ℝ) (y W1 : Fin 3 → ℝ) (W2 : Fin 3 → Fin 3 → ℝ)
    (hsym : ∀ i j, W2 i j = W2 j i) :
    E ^ 2 * lapW W2 ^ 2 =
      E ^ 2 * ((aa τ c2 W y W1 W2 + 8 * τ * c2 * W) ^ 2 + bb τ c2 W y W1 ^ 2
        + 4 * τ * quad τ c2 W y W1 + kap τ c2 y * W ^ 2) + ∑ k, dG τ c2 E W y W1 W2 k := by
  have h01 := hsym 0 1; have h02 := hsym 0 2; have h12 := hsym 1 2
  simp only [Fin.sum_univ_three, dG, dg, g, dS, dT, dV, dF, dphi, V, S, T, phi_, lphi, FF, s,
    lapW, aa, bb, quad, kap, dl]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  rw [h01, h02, h12]
  ring

end Alg

theorem hasDerivAt_line {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (k : Fin 3) :
    HasDerivAt (fun t : ℝ => f (x + t • eb k)) (pd f k x) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • eb k) (eb k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eb k)).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)

theorem hasDerivAt_line_coord (x : E3) (j k : Fin 3) (c : ℝ) :
    HasDerivAt (fun t : ℝ => (x + t • eb k) j - c) (Alg.dl j k) 0 := by
  have : (fun t : ℝ => (x + t • eb k) j - c) = fun t => (x j - c) + t * Alg.dl j k := by
    funext t
    by_cases h : j = k
    · subst h; simp [eb, Alg.dl]; ring
    · simp [h, eb, Alg.dl]
  rw [this]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Alg.dl j k)).const_add (x j - c)

section
variable (p : E3) (c2 τ : ℝ) (w : E3 → ℝ)

def yx (x : E3) : Fin 3 → ℝ := fun i => x i - p i
def W1x (x : E3) : Fin 3 → ℝ := fun i => pd w i x
def W2x (x : E3) : Fin 3 → Fin 3 → ℝ := fun i j => pd (pd w i) j x
/-- Weight `φ = s² - 2 c² s`, `s = |x - p|²`. -/
def phiW (x : E3) : ℝ := Alg.s (yx p x) ^ 2 - 2 * c2 * Alg.s (yx p x)
def Ex (x : E3) : ℝ := Real.exp (τ * phiW p c2 x)
def Gfun (k : Fin 3) (x : E3) : ℝ :=
  Ex p c2 τ x ^ 2 * Alg.g τ c2 (w x) (yx p x) (W1x w x) k
end

variable {p : E3} {c2 τ : ℝ} {w : E3 → ℝ}

theorem hasDerivAt_Gfun (hw : ContDiff ℝ 2 w) (x : E3) (k : Fin 3) :
    HasDerivAt (fun t : ℝ => Gfun p c2 τ w k (x + t • eb k))
      (Alg.dG τ c2 (Ex p c2 τ x) (w x) (yx p x) (W1x w x) (W2x w x) k) 0 := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ → E3, L = fun t => x + t • eb k := ⟨_, rfl⟩
  have hL0 : L 0 = x := by rw [hL]; simp
  rw [show (fun t : ℝ => Gfun p c2 τ w k (x + t • eb k)) = fun t => Gfun p c2 τ w k (L t) by
    rw [hL]]
  have hy : ∀ j, HasDerivAt (fun t => yx p (L t) j) (Alg.dl j k) 0 := fun j => by
    rw [hL]; exact hasDerivAt_line_coord x j k (p j)
  have hw0 : HasDerivAt (fun t => w (L t)) (W1x w x k) 0 := by
    rw [hL]; exact hasDerivAt_line (hw.differentiable (by norm_num) x) k
  have hpd : ∀ j, ContDiff ℝ 1 (pd w j) := fun j => by
    have : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (m := 1) (by norm_num)
    exact this.clm_apply contDiff_const
  have hw1 : ∀ j, HasDerivAt (fun t => W1x w (L t) j) (W2x w x j k) 0 := fun j => by
    rw [hL]; exact hasDerivAt_line ((hpd j).differentiable (by norm_num) x) k
  have hs : HasDerivAt (fun t => Alg.s (yx p (L t))) (2 * yx p x k) 0 := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hy j).fun_pow 2)
    convert this using 1
    · funext t; simp [Alg.s]
    · simp [Alg.dl, yx, hL0]
  have hphi : ∀ j, HasDerivAt (fun t => Alg.phi_ c2 (yx p (L t)) j)
      (Alg.dphi c2 (yx p x) k j) 0 := fun j => by
    have := ((hs.sub_const c2).const_mul 4).fun_mul (hy j)
    convert this using 1
    · funext t; simp only [Alg.phi_]
    · simp only [Alg.dphi, hL0]; ring
  have hE : HasDerivAt (fun t => Ex p c2 τ (L t))
      (Ex p c2 τ x * (τ * Alg.phi_ c2 (yx p x) k)) 0 := by
    have := (((hs.fun_pow 2).fun_sub (hs.const_mul (2 * c2))).const_mul τ).exp
    convert this using 1
    · funext t; simp only [Ex, phiW]
    · simp only [Ex, phiW, Alg.phi_, hL0]; push_cast; ring
  have hV : ∀ j, HasDerivAt (fun t => Alg.V τ c2 (w (L t)) (yx p (L t)) (W1x w (L t)) j)
      (Alg.dV τ c2 (w x) (yx p x) (W1x w x) (W2x w x) k j) 0 := fun j => by
    have := (hw1 j).fun_add (((hphi j).const_mul τ).fun_mul hw0)
    convert this using 1
    · funext t; simp only [Alg.V]
    · simp only [Alg.dV, hL0]; ring
  have hS : HasDerivAt (fun t => Alg.S τ c2 (w (L t)) (yx p (L t)) (W1x w (L t)))
      (Alg.dS τ c2 (w x) (yx p x) (W1x w x) (W2x w x) k) 0 := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hphi j).fun_mul (hV j))
    convert this using 1
    · funext t; simp [Alg.S]
    · simp [Alg.dS, hL0]
  have hT : HasDerivAt (fun t => Alg.T τ c2 (w (L t)) (yx p (L t)) (W1x w (L t)))
      (Alg.dT τ c2 (w x) (yx p x) (W1x w x) (W2x w x) k) 0 := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hV j).fun_pow 2)
    convert this using 1
    · funext t; simp [Alg.T]
    · simp [Alg.dT, hL0]
  have hF : HasDerivAt (fun t => Alg.FF c2 (yx p (L t))) (Alg.dF c2 (yx p x) k) 0 := by
    have := (((hs.sub_const c2).fun_pow 2).fun_mul hs).const_mul 16
    convert this using 1
    · funext t; simp only [Alg.FF]; ring
    · simp [Alg.dF, hL0]
  have hl : HasDerivAt (fun t => Alg.lphi c2 (yx p (L t))) (40 * yx p x k) 0 := by
    have := (hs.const_mul 20).sub_const (12 * c2)
    convert this using 1
    · funext t; simp only [Alg.lphi]
    · ring
  have hg : HasDerivAt (fun t => Alg.g τ c2 (w (L t)) (yx p (L t)) (W1x w (L t)) k)
      (Alg.dg τ c2 (w x) (yx p x) (W1x w x) (W2x w x) k) 0 := by
    have := ((((((hV k).fun_mul hS).const_mul (-4 * τ)).fun_add
      (((hphi k).fun_mul hT).const_mul (2 * τ))).fun_sub
      (((hl.fun_mul hw0).fun_mul (hV k)).const_mul (2 * τ))).fun_add
      (((hy k).fun_mul (hw0.fun_pow 2)).const_mul (40 * τ))
      |>.fun_sub (((hF.fun_mul (hphi k)).fun_mul (hw0.fun_pow 2)).const_mul (2 * τ ^ 3))).fun_sub
      ((hw0.fun_mul (hV k)).const_mul (16 * τ * c2))
    convert this using 1
    · funext t; simp only [Alg.g]; ring
    · simp only [Alg.dg, Alg.dl, ite_true, hL0]; push_cast; ring
  have hG := (hE.fun_pow 2).fun_mul hg
  convert hG using 1
  · funext t; simp only [Gfun]
  · simp only [Alg.dG, hL0]; push_cast; ring

variable {p : E3} {c2 τ : ℝ} {w : E3 → ℝ}

theorem s_yx_eq (p x : E3) : Alg.s (yx p x) = ‖x - p‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [Alg.s, yx]

theorem contDiff_pd {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (j : Fin 3) :
    ContDiff ℝ 1 (pd f j) := by
  have : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  exact this.clm_apply contDiff_const

theorem continuous_pd_pd {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 3) :
    Continuous (pd (pd f i) j) := by
  have h1 : ContDiff ℝ 1 (pd f i) := contDiff_pd hf i
  have : Continuous (fderiv ℝ (pd f i)) := h1.continuous_fderiv (by norm_num)
  exact this.clm_apply continuous_const

/-- Outside the topological support of `w`, all its derivatives vanish. -/
theorem pd_eq_zero_of_notMem {f : E3 → ℝ} {x : E3} (hx : x ∉ tsupport f) (j : Fin 3) :
    pd f j x = 0 := by
  have h : f =ᶠ[nhds x] fun _ => 0 := by
    have := (isClosed_tsupport f).isOpen_compl.mem_nhds hx
    filter_upwards [this] with y hy using image_eq_zero_of_notMem_tsupport hy
  simp [pd, h.fderiv_eq]

theorem tsupport_pd_subset (f : E3 → ℝ) (j : Fin 3) : tsupport (pd f j) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra h
  exact hx (pd_eq_zero_of_notMem h j)

theorem pd_pd_eq_zero_of_notMem {f : E3 → ℝ} {x : E3} (hx : x ∉ tsupport f) (i j : Fin 3) :
    pd (pd f i) j x = 0 :=
  pd_eq_zero_of_notMem (fun h => hx (tsupport_pd_subset f i h)) j

theorem continuous_Ex (p : E3) (c2 τ : ℝ) : Continuous (Ex p c2 τ) := by
  unfold Ex phiW Alg.s yx; fun_prop

section Integrals
variable (hw : ContDiff ℝ 2 w) (hcs : HasCompactSupport w)
include hw hcs

theorem integrable_dG (k : Fin 3) :
    Integrable fun x => Alg.dG τ c2 (Ex p c2 τ x) (w x) (yx p x) (W1x w x) (W2x w x) k := by
  have hc0 : Continuous w := hw.continuous
  have hc1 : ∀ j, Continuous fun x => W1x w x j := fun j => (contDiff_pd hw j).continuous
  have hc2 : ∀ i j, Continuous fun x => W2x w x i j := fun i j => continuous_pd_pd hw i j
  have hcy : ∀ j, Continuous fun x => yx p x j := fun j => by unfold yx; fun_prop
  have hE := continuous_Ex p c2 τ
  have hdG : Continuous fun x =>
      Alg.dG τ c2 (Ex p c2 τ x) (w x) (yx p x) (W1x w x) (W2x w x) k := by
    simp only [Alg.dG, Alg.dg, Alg.g, Alg.dS, Alg.dT, Alg.dV, Alg.dF, Alg.dphi, Alg.V, Alg.S,
      Alg.T, Alg.phi_, Alg.lphi, Alg.FF, Alg.s, Fin.sum_univ_three]
    fun_prop
  refine hdG.integrable_of_hasCompactSupport (hcs.mono' fun x hx => ?_)
  by_contra h
  apply hx
  dsimp only
  rw [show W1x w x = 0 from funext fun j => pd_eq_zero_of_notMem h j,
    show W2x w x = 0 from funext fun i => funext fun j => pd_pd_eq_zero_of_notMem h i j,
    image_eq_zero_of_notMem_tsupport h]
  simp [Alg.dG, Alg.dg, Alg.g, Alg.dS, Alg.dT, Alg.dV, Alg.V, Alg.S, Alg.T]

theorem integral_dG_eq_zero (k : Fin 3) :
    ∫ x, Alg.dG τ c2 (Ex p c2 τ x) (w x) (yx p x) (W1x w x) (W2x w x) k = 0 := by
  have hc0 : Continuous w := hw.continuous
  have hc1 : ∀ j, Continuous fun x => W1x w x j := fun j => (contDiff_pd hw j).continuous
  have hc2 : ∀ i j, Continuous fun x => W2x w x i j := fun i j => continuous_pd_pd hw i j
  have hcy : ∀ j, Continuous fun x => yx p x j := fun j => by unfold yx; fun_prop
  have hE := continuous_Ex p c2 τ
  have hdG : Continuous fun x =>
      Alg.dG τ c2 (Ex p c2 τ x) (w x) (yx p x) (W1x w x) (W2x w x) k := by
    simp only [Alg.dG, Alg.dg, Alg.g, Alg.dS, Alg.dT, Alg.dV, Alg.dF, Alg.dphi, Alg.V, Alg.S,
      Alg.T, Alg.phi_, Alg.lphi, Alg.FF, Alg.s, Fin.sum_univ_three]
    fun_prop
  have hG : Continuous fun x => Gfun p c2 τ w k x := by
    simp only [Gfun, Alg.g, Alg.V, Alg.S, Alg.T, Alg.phi_, Alg.lphi, Alg.FF, Alg.s,
      Fin.sum_univ_three]
    fun_prop
  -- supports
  have hzero : ∀ x, x ∉ tsupport w → W1x w x = 0 ∧ W2x w x = 0 ∧ w x = 0 := fun x hx =>
    ⟨funext fun j => pd_eq_zero_of_notMem hx j,
      funext fun i => funext fun j => pd_pd_eq_zero_of_notMem hx i j,
      image_eq_zero_of_notMem_tsupport hx⟩
  have hdGcs : HasCompactSupport fun x =>
      Alg.dG τ c2 (Ex p c2 τ x) (w x) (yx p x) (W1x w x) (W2x w x) k := by
    refine hcs.mono' fun x hx => ?_
    by_contra h
    obtain ⟨h1, h2, h0⟩ := hzero x h
    apply hx
    dsimp only
    rw [h1, h2, h0]
    simp [Alg.dG, Alg.dg, Alg.g, Alg.dS, Alg.dT, Alg.dV, Alg.V, Alg.S, Alg.T]
  have hGcs : HasCompactSupport fun x => Gfun p c2 τ w k x := by
    refine hcs.mono' fun x hx => ?_
    by_contra h
    obtain ⟨h1, -, h0⟩ := hzero x h
    apply hx
    simp only [Gfun]; rw [h1, h0]
    simp [Alg.g, Alg.V, Alg.S, Alg.T]
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (f := fun _ : E3 => (1 : ℝ)) (f' := fun _ => 0)
    (g := Gfun p c2 τ w k)
    (g' := fun x => Alg.dG τ c2 (Ex p c2 τ x) (w x) (yx p x) (W1x w x) (W2x w x) k)
    (v := eb k) (B := ContinuousLinearMap.mul ℝ ℝ)
    (by simp) (by simpa using hdG.integrable_of_hasCompactSupport hdGcs)
    (by simpa using hG.integrable_of_hasCompactSupport hGcs)
    (fun x _ => by unfold HasLineDerivAt; exact hasDerivAt_const _ _)
    (fun x _ => hasDerivAt_Gfun hw x k)
  simpa using key

end Integrals

/-- The Carleman constant. -/
def carlemanK (a2 b2 c2 τ : ℝ) : ℝ :=
  64 * τ ^ 3 * (a2 * (c2 - b2) ^ 2 * (12 * a2 - 8 * c2)) - 64 * τ ^ 2 * c2 ^ 2 - 120 * τ

theorem kap_ge {a2 b2 c2 τ : ℝ} (hac : 2 * c2 < 3 * a2) (hbc : b2 < c2)
    (hτ : 0 ≤ τ) {y : Fin 3 → ℝ} (h1 : a2 ≤ Alg.s y) (h2 : Alg.s y ≤ b2) :
    carlemanK a2 b2 c2 τ ≤ Alg.kap τ c2 y := by
  unfold carlemanK Alg.kap
  have hA : a2 * (c2 - b2) ^ 2 * (12 * a2 - 8 * c2) ≤
      Alg.s y * (Alg.s y - c2) ^ 2 * (12 * Alg.s y - 8 * c2) := by
    have e1 : (c2 - b2) ^ 2 ≤ (Alg.s y - c2) ^ 2 := by nlinarith
    have e2 : 12 * a2 - 8 * c2 ≤ 12 * Alg.s y - 8 * c2 := by linarith
    have p1 : 0 ≤ 12 * a2 - 8 * c2 := by linarith
    have := mul_le_mul (mul_le_mul h1 e1 (sq_nonneg _) (by linarith)) e2 p1
      (mul_nonneg (by linarith) (sq_nonneg _))
    linarith
  have : 0 ≤ τ ^ 3 := pow_nonneg hτ 3
  nlinarith [mul_le_mul_of_nonneg_left hA this]

theorem pointwise_lower {a2 b2 : ℝ} (hw : ContDiff ℝ 2 w) (hac : 2 * c2 < 3 * a2)
    (hbc : b2 < c2) (hτ : 0 ≤ τ)
    (hsupp : ∀ x, w x ≠ 0 → a2 ≤ ‖x - p‖ ^ 2 ∧ ‖x - p‖ ^ 2 ≤ b2) (x : E3) :
    carlemanK a2 b2 c2 τ * (Ex p c2 τ x ^ 2 * w x ^ 2) +
      ∑ k, Alg.dG τ c2 (Ex p c2 τ x) (w x) (yx p x) (W1x w x) (W2x w x) k ≤
      Ex p c2 τ x ^ 2 * (Δ w x) ^ 2 := by
  have hlap : Δ w x = Alg.lapW (W2x w x) := by
    rw [laplacian_eq_sum_pd hw]; rfl
  rw [hlap, Alg.identity τ c2 (Ex p c2 τ x) (w x) (yx p x) (W1x w x) (W2x w x)
    (fun i j => pd_pd_symm hw i j x)]
  have hs0 : 0 ≤ Alg.s (yx p x) := by rw [s_yx_eq]; positivity
  have hq : 0 ≤ Alg.quad τ c2 (w x) (yx p x) (W1x w x) := by
    unfold Alg.quad Alg.T; positivity
  have hk : carlemanK a2 b2 c2 τ * w x ^ 2 ≤ Alg.kap τ c2 (yx p x) * w x ^ 2 := by
    by_cases h0 : w x = 0
    · simp [h0]
    · obtain ⟨h1, h2⟩ := hsupp x h0
      rw [← s_yx_eq] at h1 h2
      exact mul_le_mul_of_nonneg_right (kap_ge hac hbc hτ h1 h2) (sq_nonneg _)
  have hE : 0 ≤ Ex p c2 τ x ^ 2 := sq_nonneg _
  have : carlemanK a2 b2 c2 τ * w x ^ 2 ≤
      (Alg.aa τ c2 (w x) (yx p x) (W1x w x) (W2x w x) + 8 * τ * c2 * w x) ^ 2 +
        Alg.bb τ c2 (w x) (yx p x) (W1x w x) ^ 2 + 4 * τ * Alg.quad τ c2 (w x) (yx p x) (W1x w x) +
        Alg.kap τ c2 (yx p x) * w x ^ 2 := by
    nlinarith [sq_nonneg (Alg.aa τ c2 (w x) (yx p x) (W1x w x) (W2x w x) + 8 * τ * c2 * w x),
      sq_nonneg (Alg.bb τ c2 (w x) (yx p x) (W1x w x)), mul_nonneg hτ hq]
  nlinarith [mul_le_mul_of_nonneg_left this hE]

/-- **Carleman estimate** with the weight `exp (τ (s² - 2 c² s))`, `s = |x - p|²`, for `C²`
functions supported in the shell `a² ≤ s ≤ b²`, `2c²/3 < a²`, `b² < c²`. -/
theorem carleman {a2 b2 : ℝ} (hw : ContDiff ℝ 2 w) (hcs : HasCompactSupport w)
    (hac : 2 * c2 < 3 * a2) (hbc : b2 < c2) (hτ : 0 ≤ τ)
    (hsupp : ∀ x, w x ≠ 0 → a2 ≤ ‖x - p‖ ^ 2 ∧ ‖x - p‖ ^ 2 ≤ b2) :
    carlemanK a2 b2 c2 τ * ∫ x, Ex p c2 τ x ^ 2 * w x ^ 2 ≤
      ∫ x, Ex p c2 τ x ^ 2 * (Δ w x) ^ 2 := by
  have hE := continuous_Ex p c2 τ
  have hc0 : Continuous w := hw.continuous
  have hlapc : Continuous (Δ w) := by
    have : Δ w = fun x => ∑ i, pd (pd w i) i x := funext (laplacian_eq_sum_pd hw)
    have h := fun i => continuous_pd_pd hw i i
    rw [this]; fun_prop
  have hsub : ∀ F : E3 → ℝ, (∀ x, x ∉ tsupport w → F x = 0) → HasCompactSupport F := fun F hF =>
    hcs.mono' fun x hx => by by_contra h; exact hx (hF x h)
  have i1 : Integrable fun x => Ex p c2 τ x ^ 2 * w x ^ 2 :=
    (by fun_prop : Continuous fun x => Ex p c2 τ x ^ 2 * w x ^ 2).integrable_of_hasCompactSupport
      (hsub _ fun x h => by simp [image_eq_zero_of_notMem_tsupport h])
  have i2 : Integrable fun x => Ex p c2 τ x ^ 2 * (Δ w x) ^ 2 :=
    (by fun_prop : Continuous fun x => Ex p c2 τ x ^ 2 * (Δ w x) ^ 2)
      |>.integrable_of_hasCompactSupport
      (hsub _ fun x h => by
        simp [laplacian_eq_sum_pd hw, pd_pd_eq_zero_of_notMem h])
  have i3 := fun k => integrable_dG (p := p) (c2 := c2) (τ := τ) hw hcs k
  have hmono := integral_mono ((i1.const_mul (carlemanK a2 b2 c2 τ)).add (integrable_finsetSum _
    fun k _ => i3 k)) i2 fun x => pointwise_lower hw hac hbc hτ hsupp x
  simp only [Pi.add_apply] at hmono
  rw [integral_add (i1.const_mul _) (integrable_finsetSum _ fun k _ => i3 k),
    integral_finsetSum _ fun k _ => i3 k, integral_const_mul] at hmono
  simpa [integral_dG_eq_zero hw hcs] using hmono

variable {p : E3} {c2 τ : ℝ}

theorem laplacian_continuous {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  have : Δ f = fun x => ∑ i, pd (pd f i) i x := funext (laplacian_eq_sum_pd hf)
  have h := fun i => continuous_pd_pd hf i i
  rw [this]; fun_prop

theorem laplacian_eq_zero_of_notMem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E3 → F} {x : E3} (hx : x ∉ tsupport f) : Δ f x = 0 := by
  have h : f =ᶠ[nhds x] fun _ => 0 := by
    have := (isClosed_tsupport f).isOpen_compl.mem_nhds hx
    filter_upwards [this] with y hy using image_eq_zero_of_notMem_tsupport hy
  rw [(laplacian_congr_nhds h).eq_of_nhds]
  simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]

/-- Complex-valued Carleman estimate (real and imaginary parts added). -/
theorem carleman_complex {a2 b2 : ℝ} {v : E3 → ℂ} (hv : ContDiff ℝ 2 v) (hcs : HasCompactSupport v)
    (hac : 2 * c2 < 3 * a2) (hbc : b2 < c2) (hτ : 0 ≤ τ)
    (hsupp : ∀ x, v x ≠ 0 → a2 ≤ ‖x - p‖ ^ 2 ∧ ‖x - p‖ ^ 2 ≤ b2) :
    carlemanK a2 b2 c2 τ * ∫ x, Ex p c2 τ x ^ 2 * ‖v x‖ ^ 2 ≤
      ∫ x, Ex p c2 τ x ^ 2 * ‖Δ v x‖ ^ 2 := by
  set v1 : E3 → ℝ := Complex.reCLM ∘ v with hv1
  set v2 : E3 → ℝ := Complex.imCLM ∘ v with hv2
  have c1 : ContDiff ℝ 2 v1 := Complex.reCLM.contDiff.comp hv
  have c2' : ContDiff ℝ 2 v2 := Complex.imCLM.contDiff.comp hv
  have l1 : ∀ x, Δ v1 x = (Δ v x).re := fun x =>
    (hv.contDiffAt).laplacian_CLM_comp_left (l := Complex.reCLM)
  have l2 : ∀ x, Δ v2 x = (Δ v x).im := fun x =>
    (hv.contDiffAt).laplacian_CLM_comp_left (l := Complex.imCLM)
  have cs1 : HasCompactSupport v1 := hcs.comp_left (by simp)
  have cs2 : HasCompactSupport v2 := hcs.comp_left (by simp)
  have s1 : ∀ x, v1 x ≠ 0 → a2 ≤ ‖x - p‖ ^ 2 ∧ ‖x - p‖ ^ 2 ≤ b2 := fun x h =>
    hsupp x fun h0 => h (by simp [hv1, h0])
  have s2 : ∀ x, v2 x ≠ 0 → a2 ≤ ‖x - p‖ ^ 2 ∧ ‖x - p‖ ^ 2 ≤ b2 := fun x h =>
    hsupp x fun h0 => h (by simp [hv2, h0])
  have k1 := carleman c1 cs1 hac hbc hτ s1
  have k2 := carleman c2' cs2 hac hbc hτ s2
  have hE := continuous_Ex p c2 τ
  have int_of : ∀ (g : E3 → ℝ), Continuous g → HasCompactSupport g →
      Integrable fun x => Ex p c2 τ x ^ 2 * g x ^ 2 := fun g hg hgc =>
    (by fun_prop : Continuous fun x => Ex p c2 τ x ^ 2 * g x ^ 2).integrable_of_hasCompactSupport
      (hgc.mono fun x hx h0 => hx (by simp [h0]))
  have lc1 := laplacian_continuous c1
  have lc2 := laplacian_continuous c2'
  have lcs1 : HasCompactSupport (Δ v1) :=
    cs1.mono' fun x hx => by by_contra h; exact hx (laplacian_eq_zero_of_notMem h)
  have lcs2 : HasCompactSupport (Δ v2) :=
    cs2.mono' fun x hx => by by_contra h; exact hx (laplacian_eq_zero_of_notMem h)
  have e1 : (fun x => Ex p c2 τ x ^ 2 * ‖v x‖ ^ 2) =
      fun x => Ex p c2 τ x ^ 2 * v1 x ^ 2 + Ex p c2 τ x ^ 2 * v2 x ^ 2 := by
    funext x; rw [Complex.sq_norm, Complex.normSq_apply]; simp [hv1, hv2]; ring
  have e2 : (fun x => Ex p c2 τ x ^ 2 * ‖Δ v x‖ ^ 2) =
      fun x => Ex p c2 τ x ^ 2 * (Δ v1 x) ^ 2 + Ex p c2 τ x ^ 2 * (Δ v2 x) ^ 2 := by
    funext x; rw [Complex.sq_norm, Complex.normSq_apply, l1, l2]; ring
  rw [e1, e2, integral_add (int_of _ c1.continuous cs1) (int_of _ c2'.continuous cs2),
    integral_add (int_of _ lc1 lcs1) (int_of _ lc2 lcs2), mul_add]
  exact add_le_add k1 k2

end MathlibExt.Analysis.PDE.SchrodingerCarleman3D
