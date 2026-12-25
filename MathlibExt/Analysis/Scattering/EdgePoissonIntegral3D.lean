/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.EdgeDipoleImages3D
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# The shifted quarter-space Poisson integral (AH106a adjacent-face, piece P2b)

For data `g` on the face `{x₁ = b}` (a smooth function of the face coordinates `(w₀, w₂)` with
compact support) and a height `s > 0`, the shifted Poisson integral
`U(x) = ∫ g(w) E_{z_w}(x) dw`, `z_w = (w₀, b + s, w₂)`, superposes the image dipoles of
`EdgeDipoleImages3D` placed at height `s` above the face, with images across `{x₀ = c}`.

* `laplacian_param_integral`, `fderiv_param_integral_apply`: differentiation under the integral
  for a compactly supported parameter integral (from `ContDiffOn.parametric_integral` and
  `hasFDerivAt_integral_of_contDiffOn`).
* `contDiffOn_edgePoisson`: `U` is `C^∞` on `{x₁ < b + s}` (a neighbourhood of the closed cube).
* `laplacian_edgePoisson_eq_zero`: `U` is harmonic there.
* `edgePoisson_of_eq`: `U = 0` on the face `{x₀ = c}`.
* `fderiv_edgePoisson_normal`: on `{x₀ = c}`,
  `∂₀U(x) = ∫ g(w) 6 (b + s - x₁)(w₀ - c) / |x - z_w|⁵ dw`, the edge kernel at height `s`.
* `contDiff_cutoff_mul_edgePoisson`: a cut-off supported in `{x₁ < b + s}` times `U` is `C^∞`
  on `ℝ³`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Laplacian InnerProductSpace Filter Topology Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D

open MathlibExt.Analysis.PDE.CoordReflectWeyl
open MathlibExt.Analysis.Scattering.EdgeDipoleImages3D

/-! ## Differentiation under a compactly supported parameter integral -/

section Param

variable {F : R3 → ℝ × ℝ → ℝ} {u : Set R3} {k : Set (ℝ × ℝ)}

theorem contDiffAt_left (hu : IsOpen u) (hF : ContDiffOn ℝ ∞ F.uncurry (u ×ˢ k)) {y : R3}
    (hy : y ∈ u) {w : ℝ × ℝ} (hw : w ∈ k) : ContDiffAt ℝ ∞ (fun x => F x w) y := by
  have h : ContDiffOn ℝ ∞ (fun x => F x w) u :=
    hF.comp (by fun_prop : ContDiff ℝ ∞ fun x : R3 => (x, w)).contDiffOn fun x hx => ⟨hx, hw⟩
  exact h.contDiffAt (hu.mem_nhds hy)

/-- The partial derivative `(y, w) ↦ ∂_v F(·, w)(y)` is again smooth on `u ×ˢ k`. -/
theorem contDiffOn_dir_left (hu : IsOpen u) (hF : ContDiffOn ℝ ∞ F.uncurry (u ×ˢ k)) (v : R3) :
    ContDiffOn ℝ ∞ (fun p : R3 × (ℝ × ℝ) => fderiv ℝ (fun x => F x p.2) p.1 v) (u ×ˢ k) := by
  have h := (hF.of_le (by simp : ((∞ : ℕ∞ω) + 1) ≤ ∞)).fderiv_left hu (n := ∞)
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn h

theorem integrableOn_fderiv_left (hu : IsOpen u) (hk : IsCompact k)
    (hF : ContDiffOn ℝ ∞ F.uncurry (u ×ˢ k)) {y : R3} (hy : y ∈ u) :
    IntegrableOn (fun w => fderiv ℝ (fun x => F x w) y) k := by
  have h := (hF.of_le (by simp : ((0 : ℕ∞ω) + 1) ≤ ∞)).fderiv_left hu (n := 0)
  have hc : ContinuousOn (fun w => fderiv ℝ (fun x => F x w) y) k :=
    h.continuousOn.comp (Continuous.prodMk_right y).continuousOn fun w hw => ⟨hy, hw⟩
  exact hc.integrableOn_compact hk

theorem integrableOn_of_contDiffOn (hk : IsCompact k) (hF : ContDiffOn ℝ ∞ F.uncurry (u ×ˢ k))
    {y : R3} (hy : y ∈ u) : IntegrableOn (fun w => F y w) k := by
  have hc : ContinuousOn (fun w => F y w) k :=
    hF.continuousOn.comp (Continuous.prodMk_right y).continuousOn fun w hw => ⟨hy, hw⟩
  exact hc.integrableOn_compact hk

/-- Differentiation under the integral sign, directional form. -/
theorem fderiv_param_integral_apply (hu : IsOpen u) (hk : IsCompact k)
    (hF : ContDiffOn ℝ ∞ F.uncurry (u ×ˢ k)) {y : R3} (hy : y ∈ u) (v : R3) :
    fderiv ℝ (fun x => ∫ w in k, F x w) y v = ∫ w in k, fderiv ℝ (fun x => F x w) y v := by
  rw [(hasFDerivAt_integral_of_contDiffOn (hu.mem_nhds hy) hk hk.measure_lt_top.ne subset_rfl
    (hF.of_le (by simp))).fderiv]
  exact ContinuousLinearMap.integral_apply (integrableOn_fderiv_left hu hk hF hy) v

theorem contDiffOn_param_integral (hu : IsOpen u) (hk : IsCompact k)
    (hF : ContDiffOn ℝ ∞ F.uncurry (u ×ˢ k)) : ContDiffOn ℝ ∞ (fun x => ∫ w in k, F x w) u :=
  hF.parametric_integral hu hk subset_rfl hk.measure_lt_top.ne

/-- **Laplacian under the integral sign.** -/
theorem laplacian_param_integral (hu : IsOpen u) (hk : IsCompact k)
    (hF : ContDiffOn ℝ ∞ F.uncurry (u ×ˢ k)) {x : R3} (hx : x ∈ u) :
    Δ (fun x => ∫ w in k, F x w) x = ∫ w in k, Δ (fun x => F x w) x := by
  set e := stdOrthonormalBasis ℝ R3
  have hU := contDiffOn_param_integral hu hk hF
  have hUd : DifferentiableAt ℝ (fderiv ℝ (fun x => ∫ w in k, F x w)) x :=
    ((hU.contDiffAt (hu.mem_nhds hx)).fderiv_right (m := 1) (by simp)).differentiableAt
      one_ne_zero
  rw [laplacian_eq_sum_fderiv_fderiv]
  have hterm : ∀ i, fderiv ℝ (fderiv ℝ (fun x => ∫ w in k, F x w)) x (e i) (e i) =
      ∫ w in k, fderiv ℝ (fderiv ℝ (fun x => F x w)) x (e i) (e i) := by
    intro i
    rw [← fderiv_dir_apply hUd]
    have hev : (fun y => fderiv ℝ (fun x => ∫ w in k, F x w) y (e i)) =ᶠ[𝓝 x]
        fun y => ∫ w in k, fderiv ℝ (fun x => F x w) y (e i) := by
      filter_upwards [hu.mem_nhds hx] with y hy using fderiv_param_integral_apply hu hk hF hy _
    rw [hev.fderiv_eq]
    have hG := contDiffOn_dir_left hu hF (e i)
    rw [fderiv_param_integral_apply (F := fun y w => fderiv ℝ (fun x => F x w) y (e i)) hu hk hG hx]
    refine setIntegral_congr_fun hk.measurableSet fun w hw => ?_
    exact fderiv_dir_apply (((contDiffAt_left hu hF hx hw).fderiv_right (m := 1)
      (by simp)).differentiableAt one_ne_zero) _ _
  refine (Finset.sum_congr rfl fun i _ => hterm i).trans ?_
  rw [← integral_finsetSum]
  · refine setIntegral_congr_fun hk.measurableSet fun w _ => ?_
    rw [laplacian_eq_sum_fderiv_fderiv]
  · intro i _
    have hG := contDiffOn_dir_left hu hF (e i)
    have h2 := integrableOn_fderiv_left (F := fun y w => fderiv ℝ (fun x => F x w) y (e i))
      hu hk hG hx
    refine ((ContinuousLinearMap.apply ℝ ℝ (e i)).integrable_comp h2).congr ?_
    refine (ae_restrict_mem hk.measurableSet).mono fun w hw => ?_
    simp only [ContinuousLinearMap.apply_apply]
    exact fderiv_dir_apply (((contDiffAt_left hu hF hx hw).fderiv_right (m := 1)
      (by simp)).differentiableAt one_ne_zero) _ _

end Param

/-! ## Joint smoothness of the image kernel in the pole and the point -/

theorem contDiffAt_dipole_joint (j : Fin 3) {p : R3 × R3} (hp : p.1 ≠ p.2) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun q : R3 × R3 => dipole j q.2 q.1) p := by
  have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
  have hsub : ContDiff ℝ n (fun q : R3 × R3 => q.1 - q.2) := contDiff_fst.sub contDiff_snd
  have hnum : ContDiff ℝ n (fun q : R3 × R3 => q.2 j - q.1 j) :=
    ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).sub
      ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff.comp contDiff_fst)
  exact hnum.contDiffAt.div (((contDiffAt_norm ℝ hne).comp p hsub.contDiffAt).pow 3)
    (pow_ne_zero 3 (norm_ne_zero_iff.2 hne))

/-- The point of the plane `{x₁ = h}` with face coordinates `w = (w₀, w₂)`. -/
noncomputable def facePt (h : ℝ) (w : ℝ × ℝ) : R3 :=
  w.1 • EuclideanSpace.single 0 1 + h • EuclideanSpace.single 1 1 + w.2 • EuclideanSpace.single 2 1

@[simp] theorem facePt_zero (h : ℝ) (w : ℝ × ℝ) : facePt h w 0 = w.1 := by simp [facePt]
@[simp] theorem facePt_one (h : ℝ) (w : ℝ × ℝ) : facePt h w 1 = h := by simp [facePt]
@[simp] theorem facePt_two (h : ℝ) (w : ℝ × ℝ) : facePt h w 2 = w.2 := by simp [facePt]

theorem contDiff_facePt (h : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (facePt h) := by
  unfold facePt
  fun_prop

/-- The integrand of the shifted Poisson integral, as a function of `(x, w)`. -/
noncomputable def poissonIntegrand (c b s : ℝ) (g : ℝ × ℝ → ℝ) (x : R3) (w : ℝ × ℝ) : ℝ :=
  g w * edgeDipole 0 c 1 (facePt (b + s) w) x

/-- The open half-space below the poles. -/
def belowPoles (b s : ℝ) : Set R3 := {x | x 1 < b + s}

theorem isOpen_belowPoles (b s : ℝ) : IsOpen (belowPoles b s) :=
  isOpen_lt (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).continuous continuous_const

theorem ne_facePt_of_mem {b s : ℝ} {x : R3} (hx : x ∈ belowPoles b s) (c : ℝ) (w : ℝ × ℝ) :
    x ≠ facePt (b + s) w ∧ x ≠ coordReflect 0 c (facePt (b + s) w) := by
  have h1 : x 1 < b + s := hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, facePt_one] at h1; exact lt_irrefl _ h1
  · rw [h, coordReflect_apply_ne (by decide), facePt_one] at h1; exact lt_irrefl _ h1

theorem contDiffOn_poissonIntegrand (c b s : ℝ) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (k : Set (ℝ × ℝ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (poissonIntegrand c b s g)) (belowPoles b s ×ˢ k) := by
  intro p hp
  have hne := ne_facePt_of_mem hp.1 c p.2
  have hz : ContDiff ℝ ∞ (fun q : R3 × (ℝ × ℝ) => facePt (b + s) q.2) :=
    (contDiff_facePt _).comp contDiff_snd
  have hzr : ContDiff ℝ ∞ (fun q : R3 × (ℝ × ℝ) => coordReflect 0 c (facePt (b + s) q.2)) :=
    (contDiff_coordReflect 0 c).comp hz
  have h1 : ContDiffAt ℝ ∞ ((fun q : R3 × R3 => dipole 1 q.2 q.1) ∘
      fun q : R3 × (ℝ × ℝ) => (q.1, facePt (b + s) q.2)) p :=
    ContDiffAt.comp p (contDiffAt_dipole_joint 1 hne.1) (contDiff_fst.prodMk hz).contDiffAt
  have h2 : ContDiffAt ℝ ∞ ((fun q : R3 × R3 => dipole 1 q.2 q.1) ∘
      fun q : R3 × (ℝ × ℝ) => (q.1, coordReflect 0 c (facePt (b + s) q.2))) p :=
    ContDiffAt.comp p (contDiffAt_dipole_joint 1 hne.2) (contDiff_fst.prodMk hzr).contDiffAt
  exact ((hg.comp contDiff_snd).contDiffAt.mul (h1.sub h2)).contDiffWithinAt

/-! ## The shifted Poisson integral -/

/-- **The shifted quarter-space Poisson integral** of face data `g`: image dipoles at height `s`
above the face `{x₁ = b}`, odd across the face `{x₀ = c}`. -/
noncomputable def edgePoisson (c b s : ℝ) (g : ℝ × ℝ → ℝ) (x : R3) : ℝ :=
  ∫ w, poissonIntegrand c b s g x w

theorem edgePoisson_eq_setIntegral (c b s : ℝ) (g : ℝ × ℝ → ℝ) :
    edgePoisson c b s g = fun x => ∫ w in tsupport g, poissonIntegrand c b s g x w := by
  funext x
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
  simp [poissonIntegrand, image_eq_zero_of_notMem_tsupport hw]

variable {c b s : ℝ} {g : ℝ × ℝ → ℝ}

theorem contDiffOn_edgePoisson (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ContDiffOn ℝ ∞ (edgePoisson c b s g) (belowPoles b s) := by
  rw [edgePoisson_eq_setIntegral]
  exact contDiffOn_param_integral (isOpen_belowPoles b s) hgc
    (contDiffOn_poissonIntegrand c b s hg _)

/-- **The shifted Poisson integral is harmonic below the poles.** -/
theorem laplacian_edgePoisson_eq_zero (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    {x : R3} (hx : x ∈ belowPoles b s) : Δ (edgePoisson c b s g) x = 0 := by
  rw [edgePoisson_eq_setIntegral, laplacian_param_integral (isOpen_belowPoles b s) hgc
    (contDiffOn_poissonIntegrand c b s hg _) hx]
  refine (setIntegral_congr_fun hgc.isCompact.measurableSet fun w _ => ?_).trans
    (integral_zero _ _)
  have hne := ne_facePt_of_mem hx c w
  have : (fun x => poissonIntegrand c b s g x w) = g w • edgeDipole 0 c 1 (facePt (b + s) w) := by
    funext y; simp [poissonIntegrand]
  rw [this, laplacian_smul _ (contDiffAt_edgeDipole 0 c 1 hne.1 hne.2),
    laplacian_edgeDipole_eq_zero 0 c 1 hne.1 hne.2, smul_zero]

/-- **The shifted Poisson integral vanishes on the face `{x₀ = c}`.** -/
theorem edgePoisson_of_eq {x : R3} (hx : x 0 = c) : edgePoisson c b s g x = 0 := by
  unfold edgePoisson
  simp [poissonIntegrand, edgeDipole_of_eq (i := 0) (j := 1) (by decide) _ hx]

/-- **Neumann data on the face `{x₀ = c}`: the edge kernel at height `s`.** -/
theorem fderiv_edgePoisson_normal (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {x : R3}
    (hx : x ∈ belowPoles b s) (hx0 : x 0 = c) :
    fderiv ℝ (edgePoisson c b s g) x (EuclideanSpace.single 0 1) =
      ∫ w, g w * (6 * (b + s - x 1) * (w.1 - c) / ‖x - facePt (b + s) w‖ ^ 5) := by
  rw [edgePoisson_eq_setIntegral, fderiv_param_integral_apply (isOpen_belowPoles b s) hgc
    (contDiffOn_poissonIntegrand c b s hg _) hx]
  refine (setIntegral_congr_fun hgc.isCompact.measurableSet fun w _ => ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_)
  · have hne := ne_facePt_of_mem hx c w
    have : (fun x => poissonIntegrand c b s g x w) =
        fun y => g w * edgeDipole 0 c 1 (facePt (b + s) w) y := rfl
    simp only [this]
    rw [fderiv_const_mul ((contDiffAt_edgeDipole 0 c 1 hne.1 hne.2 (n := 1)).differentiableAt
      one_ne_zero), smul_apply, smul_eq_mul,
      fderiv_edgeDipole_normal (i := 0) (j := 1) (by decide) hx0 hne.1]
    simp
  · simp [image_eq_zero_of_notMem_tsupport hw]

/-- **The cut-off shifted Poisson integral is `C^∞` on `ℝ³`.** -/
theorem contDiff_cutoff_mul_edgePoisson (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : ∀ x ∈ tsupport χ, x 1 < b + s) :
    ContDiff ℝ ∞ (fun x => χ x * edgePoisson c b s g x) :=
  contDiff_mul_of_tsupport_subset (isOpen_belowPoles b s) hχ (contDiffOn_edgePoisson hg hgc) hs

/-! ## The Poisson kernel of the face -/

/-- The half-space Poisson kernel at height `s`, times `2π`. -/
noncomputable def poisson2 (s : ℝ) (u : ℝ × ℝ) : ℝ :=
  s / ((u.1 ^ 2 + u.2 ^ 2 + s ^ 2) * √(u.1 ^ 2 + u.2 ^ 2 + s ^ 2))

theorem integral_Ioi_radial_poisson {s : ℝ} (hs : 0 < s) :
    ∫ r in Ioi (0 : ℝ), r * (s / ((r ^ 2 + s ^ 2) * √(r ^ 2 + s ^ 2))) = 1 := by
  have hq : ∀ r : ℝ, 0 < r ^ 2 + s ^ 2 := fun r => by positivity
  have hF : ∀ r, HasDerivAt (fun r : ℝ => -s * (√(r ^ 2 + s ^ 2))⁻¹)
      (r * (s / ((r ^ 2 + s ^ 2) * √(r ^ 2 + s ^ 2)))) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + s ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const (s ^ 2)
    have h2 := ((h1.sqrt (hq r).ne').inv (Real.sqrt_pos.2 (hq r)).ne').const_mul (-s)
    convert h2 using 1
    have hsq := Real.sq_sqrt (hq r).le
    have hpos := Real.sqrt_pos.2 (hq r)
    field_simp
    rw [hsq]
  have hcont : Continuous (fun r : ℝ => -s * (√(r ^ 2 + s ^ 2))⁻¹) := by
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun r => (Real.sqrt_pos.2 (hq r)).ne')
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont.continuousWithinAt (fun r _ => hF r)
    (fun r hr => by have := hq r; have := Real.sqrt_pos.2 (hq r); have : (0:ℝ) < r := hr; positivity)
    (l := 0)]
  · simp [Real.sqrt_sq hs.le, hs.ne']
  · have : Tendsto (fun r : ℝ => √(r ^ 2 + s ^ 2)) atTop atTop := by
      refine Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ ?_)
      exact tendsto_pow_atTop two_ne_zero
    simpa using (this.inv_tendsto_atTop).const_mul (-s)

theorem integral_poisson2 {s : ℝ} (hs : 0 < s) : ∫ u, poisson2 s u = 2 * Real.pi := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have h : ∀ p : ℝ × ℝ, p.1 • poisson2 s (polarCoord.symm p) =
      (p.1 * (s / ((p.1 ^ 2 + s ^ 2) * √(p.1 ^ 2 + s ^ 2)))) * (1 : ℝ) := by
    intro p
    have : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq p.2]
    simp [poisson2, polarCoord_symm_apply, this]
  simp_rw [h]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_mul (f := fun r : ℝ => r * (s / ((r ^ 2 + s ^ 2) * √(r ^ 2 + s ^ 2))))
      (g := fun _ : ℝ => (1 : ℝ)), integral_Ioi_radial_poisson hs]
  simp
  rw [max_eq_left (by positivity)]; ring

theorem integrable_poisson2 {s : ℝ} (hs : 0 < s) : Integrable (poisson2 s) :=
  Integrable.of_integral_ne_zero (by rw [integral_poisson2 hs]; positivity)

theorem poisson2_nonneg {s : ℝ} (hs : 0 < s) (u : ℝ × ℝ) : 0 ≤ poisson2 s u := by
  unfold poisson2; positivity

theorem poisson2_smul {s : ℝ} (hs : 0 < s) (u : ℝ × ℝ) :
    poisson2 s (s • u) = poisson2 1 u / s ^ 2 := by
  have hq : 0 < u.1 ^ 2 + u.2 ^ 2 + 1 := by positivity
  have e1 : (s • u).1 ^ 2 + (s • u).2 ^ 2 + s ^ 2 = s ^ 2 * (u.1 ^ 2 + u.2 ^ 2 + 1) := by
    simp [Prod.smul_fst, Prod.smul_snd]; ring
  have e2 : √(s ^ 2 * (u.1 ^ 2 + u.2 ^ 2 + 1)) = s * √(u.1 ^ 2 + u.2 ^ 2 + 1) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  unfold poisson2
  rw [e1, e2]
  have := Real.sqrt_pos.2 hq
  field_simp

/-- Rescaling `u ↦ s • u` turns `P_s` into `P_1`. -/
theorem integral_poisson2_mul_rescale (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ u, poisson2 s u * f (v - u) = ∫ u, poisson2 1 u * f (v - s • u) := by
  have h := Measure.integral_comp_smul (μ := (volume : Measure (ℝ × ℝ)))
    (fun u => poisson2 s u * f (v - u)) s
  simp only [poisson2_smul hs] at h
  rw [show Module.finrank ℝ (ℝ × ℝ) = 2 by simp] at h
  have hs0 : (s ^ 2)⁻¹ ≠ 0 := by positivity
  have hab : |(s ^ 2)⁻¹| = (s ^ 2)⁻¹ := abs_of_pos (by positivity)
  have : ∫ u, poisson2 1 u / s ^ 2 * f (v - s • u) =
      (s ^ 2)⁻¹ * ∫ u, poisson2 1 u * f (v - s • u) := by
    rw [← integral_const_mul]; congr 1; funext u; ring
  rw [this, hab, smul_eq_mul] at h
  exact (mul_left_cancel₀ hs0 h).symm

/-- **The Poisson kernel is an approximate identity** (pointwise, for bounded continuous data):
`∫ P_s(u) f(v - u) du → 2π f(v)` as `s → 0⁺`. -/
theorem tendsto_poisson2_conv {f : ℝ × ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ w, |f w| ≤ M) (v : ℝ × ℝ) :
    Tendsto (fun s => ∫ u, poisson2 s u * f (v - u)) (𝓝[>] 0) (𝓝 (2 * Real.pi * f v)) := by
  have hres : ∀ s, 0 < s → ∫ u, poisson2 s u * f (v - u) = ∫ u, poisson2 1 u * f (v - s • u) :=
    fun s hs => integral_poisson2_mul_rescale f v hs
  have hlim : Tendsto (fun s : ℝ => ∫ u, poisson2 1 u * f (v - s • u)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u, poisson2 1 u * f v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => M * poisson2 1 u) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun s => ((integrable_poisson2 one_pos).aestronglyMeasurable.mul
        (hf.comp (by fun_prop : Continuous fun u : ℝ × ℝ => v - s • u)).aestronglyMeasurable)
    · exact Eventually.of_forall fun s => Eventually.of_forall fun u => by
        rw [norm_mul, Real.norm_of_nonneg (poisson2_nonneg one_pos u), Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM _) (poisson2_nonneg one_pos u)
    · exact (integrable_poisson2 one_pos).const_mul M
    · refine Eventually.of_forall fun u => ?_
      have : Tendsto (fun s : ℝ => v - s • u) (𝓝[>] 0) (𝓝 v) := by
        have h0 : Tendsto (fun s : ℝ => v - s • u) (𝓝 0) (𝓝 (v - (0 : ℝ) • u)) :=
          (continuous_const.sub (continuous_id.smul continuous_const)).tendsto 0
        simpa using h0.mono_left nhdsWithin_le_nhds
      exact ((hf.tendsto v).comp this).const_mul _
  rw [integral_mul_const, integral_poisson2 one_pos] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun s hs => (hres s hs).symm)

/-! ## The trace on the Dirichlet face and its limit -/

/-- Reflection of the face coordinates across the edge line `{w.1 = c}`. -/
def faceReflect (c : ℝ) (w : ℝ × ℝ) : ℝ × ℝ := (2 * c - w.1, w.2)

theorem continuous_faceReflect (c : ℝ) : Continuous (faceReflect c) := by
  unfold faceReflect; fun_prop

theorem coordReflect_facePt (c h : ℝ) (w : ℝ × ℝ) :
    coordReflect 0 c (facePt h w) = facePt h (faceReflect c w) := by
  ext j
  fin_cases j <;> simp [coordReflect_apply, facePt, faceReflect]

theorem norm_sub_facePt_sq (h : ℝ) (w : ℝ × ℝ) (x : R3) :
    ‖x - facePt h w‖ ^ 2 = (x 0 - w.1) ^ 2 + (x 1 - h) ^ 2 + (x 2 - w.2) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [facePt, sq_abs]

theorem dipole_facePt_of_eq {b s : ℝ} (w : ℝ × ℝ) {x : R3} (hx : x 1 = b) :
    dipole 1 (facePt (b + s) w) x = poisson2 s ((x 0, x 2) - w) := by
  have hn := norm_sub_facePt_sq (b + s) w x
  rw [hx] at hn
  have e : ‖x - facePt (b + s) w‖ = √((x 0 - w.1) ^ 2 + (x 2 - w.2) ^ 2 + s ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (x - facePt (b + s) w)), hn]; ring_nf
  unfold dipole poisson2
  rw [e, pow_succ, Real.sq_sqrt (by positivity)]
  simp [hx]

theorem poisson2_sub_faceReflect (s c : ℝ) (p w : ℝ × ℝ) :
    poisson2 s (p - faceReflect c w) = poisson2 s (faceReflect c p - w) := by
  unfold poisson2 faceReflect
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring_nf

/-- **Trace on the Dirichlet face**: on `{x₁ = b}` the edge Poisson integral is the 2D Poisson
convolution of `g` minus that of its reflection across the edge. -/
theorem edgePoisson_trace {c b s : ℝ} (g : ℝ × ℝ → ℝ) {x : R3} (hx : x 1 = b) :
    edgePoisson c b s g x = ∫ w, g w * (poisson2 s ((x 0, x 2) - w)
      - poisson2 s (faceReflect c (x 0, x 2) - w)) := by
  unfold edgePoisson poissonIntegrand edgeDipole
  congr 1; funext w
  rw [coordReflect_facePt, dipole_facePt_of_eq _ hx, dipole_facePt_of_eq _ hx,
    poisson2_sub_faceReflect]

theorem integral_mul_poisson2_sub {s : ℝ} (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    ∫ w, g w * poisson2 s (q - w) = ∫ u, poisson2 s u * g (q - u) := by
  rw [← integral_sub_left_eq_self (fun u => poisson2 s u * g (q - u)) volume q]
  simp only [sub_sub_cancel]
  congr 1; funext w; ring

theorem integrable_mul_poisson2_sub {s : ℝ} (hs : 0 < s) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (q : ℝ × ℝ) :
    Integrable (fun w => g w * poisson2 s (q - w)) := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  exact ((integrable_poisson2 hs).comp_sub_left q).bdd_mul hg.aestronglyMeasurable
    (Eventually.of_forall hC)

/-- **Boundary values of the edge Poisson integral**: as the poles approach the face
(`s → 0⁺`), the trace at `x` tends to `2π (g(p) - g(ρ p))`, `p = (x₀, x₂)`, `ρ` the edge
reflection. In particular it tends to `2π g(p)` when `g` vanishes at `ρ p`. -/
theorem tendsto_edgePoisson_trace {c b : ℝ} {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) {x : R3} (hx : x 1 = b) :
    Tendsto (fun s => edgePoisson c b s g x) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * (g (x 0, x 2) - g (faceReflect c (x 0, x 2))))) := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  have hC' : ∀ w, |g w| ≤ C := fun w => by simpa [Real.norm_eq_abs] using hC w
  have h1 := tendsto_poisson2_conv hg hC' (x 0, x 2)
  have h2 := tendsto_poisson2_conv hg hC' (faceReflect c (x 0, x 2))
  rw [mul_sub]
  refine (h1.sub h2).congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
  show _ = edgePoisson c b s g x
  rw [edgePoisson_trace g hx]
  simp_rw [mul_sub]
  rw [integral_sub (integrable_mul_poisson2_sub hs hg hgc _)
      (integrable_mul_poisson2_sub hs hg hgc _), integral_mul_poisson2_sub,
    integral_mul_poisson2_sub]

/-- **Uniform error of the approximate identity** for Lipschitz bounded data: the error at every
point is bounded by one `v`-independent quantity. -/
theorem abs_poisson2_conv_sub_le {f : ℝ × ℝ → ℝ} {K : NNReal} (hfL : LipschitzWith K f) {M : ℝ}
    (hM : ∀ w, |f w| ≤ M) (v : ℝ × ℝ) {s : ℝ} (hs : 0 < s) :
    |(∫ u, poisson2 s u * f (v - u)) - 2 * Real.pi * f v| ≤
      ∫ u, poisson2 1 u * min (2 * M) (K * (s * ‖u‖)) := by
  have hP := integrable_poisson2 one_pos
  have hf : Continuous f := hfL.continuous
  have hI1 : Integrable (fun u => poisson2 1 u * f (v - s • u)) :=
    hP.mul_bdd (c := M) (hf.comp (by fun_prop : Continuous fun u : ℝ × ℝ => v - s • u)).aestronglyMeasurable
      (Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using hM _)
  rw [integral_poisson2_mul_rescale f v hs, ← integral_poisson2 one_pos, ← integral_mul_const,
    ← integral_sub hI1 (hP.mul_const _)]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ?_ (Eventually.of_forall fun u => ?_))
  · refine (hP.const_mul (2 * M)).mono' ?_ (Eventually.of_forall fun u => ?_)
    · exact hP.aestronglyMeasurable.mul (by fun_prop : Continuous fun u : ℝ × ℝ =>
        min (2 * M) (K * (s * ‖u‖))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poisson2_nonneg one_pos u), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (poisson2_nonneg one_pos u)
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
      rw [abs_le]; constructor
      · have : 0 ≤ min (2 * M) (K * (s * ‖u‖)) :=
          le_min (by linarith) (mul_nonneg K.2 (mul_nonneg hs.le (norm_nonneg _)))
        linarith
      · exact min_le_left _ _
  · simp only
    rw [← mul_sub, abs_mul, abs_of_nonneg (poisson2_nonneg one_pos u)]
    refine mul_le_mul_of_nonneg_left ?_ (poisson2_nonneg one_pos u)
    refine le_min ?_ ?_
    · calc |f (v - s • u) - f v| ≤ |f (v - s • u)| + |f v| := abs_sub _ _
        _ ≤ 2 * M := by linarith [hM (v - s • u), hM v]
    · have := hfL.dist_le_mul (v - s • u) v
      rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hs.le] at this
      exact this

theorem tendsto_poisson2_err {M : ℝ} (hM : 0 ≤ M) (K : NNReal) :
    Tendsto (fun s : ℝ => ∫ u, poisson2 1 u * min (2 * M) (K * (s * ‖u‖))) (𝓝[>] 0) (𝓝 0) := by
  have hP := integrable_poisson2 one_pos
  have h := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
    (F := fun s u => poisson2 1 u * min (2 * M) (K * (s * ‖u‖)))
    (f := fun u => poisson2 1 u * min (2 * M) (K * ((0 : ℝ) * ‖u‖)))
    (fun u => 2 * M * poisson2 1 u)
    (Eventually.of_forall fun s => hP.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun u : ℝ × ℝ => min (2 * M) (K * (s * ‖u‖))).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => Eventually.of_forall fun u => by
      have h1 : 0 ≤ min (2 * M) (K * (s * ‖u‖)) :=
        le_min (by linarith) (mul_nonneg K.2 (mul_nonneg hs.le (norm_nonneg _)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poisson2_nonneg one_pos u), abs_of_nonneg h1,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (poisson2_nonneg one_pos u))
    (hP.const_mul _)
    (Eventually.of_forall fun u => by
      have : Continuous fun s : ℝ => poisson2 1 u * min (2 * M) (K * (s * ‖u‖)) := by fun_prop
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds)
  simpa [min_eq_right (by linarith : (0 : ℝ) ≤ 2 * M)] using h

/-- **Derivatives fall on the data**: `∂ₑ (P_s * g) = P_s * ∂ₑ g` for `C¹` compactly supported `g`. -/
theorem fderiv_poisson2_conv_apply {s : ℝ} (hs : 0 < s) {g : ℝ × ℝ → ℝ} (hgc : HasCompactSupport g)
    (hg : ContDiff ℝ 1 g) (p e : ℝ × ℝ) :
    fderiv ℝ (fun q => ∫ u, poisson2 s u * g (q - u)) p e =
      ∫ u, poisson2 s u * fderiv ℝ g (p - u) e := by
  have hloc := (integrable_poisson2 hs).locallyIntegrable
  have h := hgc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) (μ := volume) hloc hg p
  have e1 : convolution (poisson2 s) g (ContinuousLinearMap.mul ℝ ℝ) volume =
      fun q => ∫ u, poisson2 s u * g (q - u) := by
    funext q; rw [convolution_mul]
  rw [e1] at h
  rw [h.fderiv, convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hloc (hgc.fderiv ℝ) (hg.continuous_fderiv one_ne_zero),
    convolution_mul]

end MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D
