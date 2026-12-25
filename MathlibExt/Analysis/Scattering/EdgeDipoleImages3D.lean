/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import MathlibExt.Analysis.InnerProductSpace.InvNormHarmonic
public import MathlibExt.Analysis.PDE.CoordReflectWeyl

/-!
# The image dipole kernel of a right-angle edge (AH106a adjacent-face, piece P2)

Near the edge `{x_i = c, x_j = b}` of the cube, the Dirichlet problem for the Laplacian in the
quarter space `W = {x_i < c, x_j < b}` with data on the face `{x_j = b}` and zero data on the
face `{x_i = c}` is solved by the method of images. The Poisson kernel of the face `{x_j = b}` is
(up to `1/(2π)`) the dipole field `(z_j - x_j)/|x - z|³ = ∂_{x_j} |x - z|⁻¹` of a pole `z` on the
face; the image pole `ρ_i z` (reflection across `{x_i = c}`) makes it vanish on `{x_i = c}`.

This file works with the pole `z` strictly outside the cube (`z_j > b`, a dipole at height `s`
above the face). Then the kernel is smooth on a neighbourhood of the closed quarter space, so the
cut-off kernel is a `C^∞` function on all of `ℝ³` (`contDiff_cutoff_mul_edgeDipole`) and can be
used directly as Dirichlet data in the weak `H¹` framework: no boundary regularity of Poisson
integrals is needed. Its trace on the face `{x_j = b}` is the Poisson kernel at height `s`
(`edgeDipole_on_face`), an approximate delta as `s → 0`.

## Results

* `laplacian_dirDeriv`: `Δ (∂_v f) = ∂_v (Δ f)` for `f` smooth on an open set (symmetry of second
  derivatives), and `laplacian_dirDeriv_eq_zero`: a directional derivative of a harmonic function
  is harmonic.
* `dipole`, `dipole_eq_fderiv`, `laplacian_dipole_eq_zero`: the dipole field is `∂_j |x - z|⁻¹`
  and is harmonic off its pole.
* `fderiv_dipole_apply`: its gradient, explicitly.
* `edgeDipole`: dipole minus its image across `{x_i = c}`; `edgeDipole_of_eq`: it vanishes on the
  face `{x_i = c}`; `laplacian_edgeDipole_eq_zero`: harmonic off the two poles;
  `fderiv_edgeDipole_normal`: its normal derivative on `{x_i = c}` is
  `6 (z_j - x_j)(z_i - c)/|x - z|⁵`, which at height `s → 0` is the edge kernel
  `K_W(x, y) = 3 x₁' y₀' / (π |x - y|⁵)` (times `-2π`).
* `contDiff_cutoff_mul_edgeDipole`: a cut-off supported in `{x_j < z_j}` times the kernel is
  `C^∞` on `ℝ³`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Laplacian InnerProductSpace Filter Topology Set
open scoped ContDiff RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.EdgeDipoleImages3D

open MathlibExt.Analysis.PDE.CoordReflectWeyl

/-! ## Directional derivatives of harmonic functions -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem fderiv_dir_apply {h : E → ℝ} {x : E} (hd : DifferentiableAt ℝ (fderiv ℝ h) x) (a b : E) :
    fderiv ℝ (fun y => fderiv ℝ h y b) x a = fderiv ℝ (fderiv ℝ h) x a b := by
  rw [fderiv_clm_apply hd (differentiableAt_const b)]
  simp

theorem laplacian_eq_sum_fderiv_fderiv (f : E → ℝ) (x : E) :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (stdOrthonormalBasis ℝ E i)
      (stdOrthonormalBasis ℝ E i) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [iteratedFDeriv_two_apply]

theorem laplacian_dirDeriv {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {x : E} (hx : x ∈ U) (v : E) :
    Δ (fun y => fderiv ℝ f y v) x = fderiv ℝ (Δ f) x v := by
  set e := stdOrthonormalBasis ℝ E
  have hfa : ∀ y ∈ U, ContDiffAt ℝ ∞ f y := fun y hy => hf.contDiffAt (hU.mem_nhds hy)
  have hev : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  -- smoothness of directional derivatives
  have hdir : ∀ (w : E) y, y ∈ U → ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y w) y := fun w y hy =>
    ((hfa y hy).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
  have hdir2 : ∀ (w w' : E) y, y ∈ U →
      ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fun y => fderiv ℝ f y w) y w') y := fun w w' y hy =>
    ((hdir w y hy).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
  have hsymm : ∀ (g : E → ℝ) y, ContDiffAt ℝ ∞ g y → ∀ a b,
      fderiv ℝ (fderiv ℝ g) y a b = fderiv ℝ (fderiv ℝ g) y b a := fun g y hg a b =>
    (hg.isSymmSndFDerivAt (by simp)) a b
  have hdd : ∀ (g : E → ℝ) y, ContDiffAt ℝ ∞ g y → DifferentiableAt ℝ (fderiv ℝ g) y :=
    fun g y hg => (hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  -- commute: ∂_a ∂_b f = ∂_b ∂_a f near x
  have hcomm : ∀ a b y, y ∈ U → fderiv ℝ (fun y => fderiv ℝ f y b) y a =
      fderiv ℝ (fun y => fderiv ℝ f y a) y b := fun a b y hy => by
    rw [fderiv_dir_apply (hdd f y (hfa y hy)), fderiv_dir_apply (hdd f y (hfa y hy)),
      hsymm f y (hfa y hy)]
  rw [laplacian_eq_sum_fderiv_fderiv]
  have hΔ : Δ f =ᶠ[𝓝 x] fun y => ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (e i)) y (e i) := by
    filter_upwards [hev] with y hy
    rw [laplacian_eq_sum_fderiv_fderiv]
    exact Finset.sum_congr rfl fun i _ => (fderiv_dir_apply (hdd f y (hfa y hy)) _ _).symm
  rw [hΔ.fderiv_eq, fderiv_fun_sum (fun i _ => (hdir2 (e i) (e i) x hx).differentiableAt
    (by simp)), sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  set g := fun y => fderiv ℝ f y v
  rw [← fderiv_dir_apply (hdd g x (hdir v x hx))]
  have h1 : (fun y => fderiv ℝ g y (e i)) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fun y => fderiv ℝ f y (e i)) y v := by
    filter_upwards [hev] with y hy
    exact hcomm (e i) v y hy
  rw [h1.fderiv_eq]
  set k := fun y => fderiv ℝ f y (e i)
  rw [fderiv_dir_apply (hdd k x (hdir (e i) x hx)), hsymm k x (hdir (e i) x hx),
    ← fderiv_dir_apply (hdd k x (hdir (e i) x hx))]

theorem laplacian_dirDeriv_eq_zero {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hΔ : ∀ y ∈ U, Δ f y = 0) {x : E} (hx : x ∈ U) (v : E) :
    Δ (fun y => fderiv ℝ f y v) x = 0 := by
  rw [laplacian_dirDeriv hU hf hx v]
  have : Δ f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hx] with y hy using hΔ y hy
  rw [this.fderiv_eq]; simp

end Generic

/-! ## The inverse distance and the dipole field -/

/-- Euclidean three-space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

noncomputable def invNorm (y : R3) : ℝ := ‖y‖⁻¹

theorem hasFDerivAt_norm' {y : R3} (hy : y ≠ 0) :
    HasFDerivAt (fun y : R3 => ‖y‖) ((‖y‖)⁻¹ • innerSL ℝ y) y := by
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (by positivity)
  have he : (fun y : R3 => √(‖y‖ ^ 2)) = fun y => ‖y‖ := by
    funext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [he] at h
  refine h.congr_fderiv ?_
  ext w
  simp only [smul_apply, innerSL_apply_apply, Real.sqrt_sq hpos.le,
    smul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp

theorem hasFDerivAt_invNorm {y : R3} (hy : y ≠ 0) :
    HasFDerivAt invNorm (-(‖y‖ ^ 3)⁻¹ • innerSL ℝ y) y := by
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt y (hasFDerivAt_norm' hy)
  refine h.congr_fderiv ?_
  ext w
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp

theorem fderiv_invNorm_apply {y : R3} (hy : y ≠ 0) (w : R3) :
    fderiv ℝ invNorm y w = -⟪y, w⟫ / ‖y‖ ^ 3 := by
  rw [(hasFDerivAt_invNorm hy).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

theorem contDiffAt_invNorm {y : R3} (hy : y ≠ 0) {n : WithTop ℕ∞} : ContDiffAt ℝ n invNorm y :=
  (contDiffAt_norm ℝ hy).inv (norm_pos_iff.2 hy).ne'

/-- The dipole field `(z_j - x_j) / |x - z|³ = ∂_{x_j} |x - z|⁻¹`. -/
noncomputable def dipole (j : Fin 3) (z x : R3) : ℝ := (z j - x j) / ‖x - z‖ ^ 3

theorem dipole_eq_fderiv (j : Fin 3) {z x : R3} (hx : x ≠ z) :
    dipole j z x = fderiv ℝ (fun y => invNorm (y - z)) x (EuclideanSpace.single j 1) := by
  have hne : x - z ≠ 0 := sub_ne_zero.2 hx
  rw [fderiv_comp_sub, fderiv_invNorm_apply hne]
  simp [dipole, EuclideanSpace.inner_single_right]

theorem contDiffOn_invNorm_sub (z : R3) :
    ContDiffOn ℝ ∞ (fun y => invNorm (y - z)) {y | y ≠ z} := fun y hy =>
  ((contDiffAt_invNorm (sub_ne_zero.2 hy)).comp y
    (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt

theorem laplacian_invNorm_sub {z x : R3} (hx : x ≠ z) :
    Δ (fun y => invNorm (y - z)) x = 0 := by
  have h1 : Δ (fun y => invNorm (y - z)) x = Δ invNorm (x - z) := by
    simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_sub]
  rw [h1]
  exact MathlibExt.Analysis.laplacian_inv_norm_eq_zero (sub_ne_zero.2 hx)

theorem dipole_eventuallyEq (j : Fin 3) {z x : R3} (hx : x ≠ z) :
    dipole j z =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fun y => invNorm (y - z)) y (EuclideanSpace.single j 1) := by
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy using dipole_eq_fderiv j hy

/-- The dipole field is harmonic off its pole. -/
theorem laplacian_dipole_eq_zero (j : Fin 3) {z x : R3} (hx : x ≠ z) : Δ (dipole j z) x = 0 := by
  rw [(laplacian_congr_nhds (dipole_eventuallyEq j hx)).eq_of_nhds]
  exact laplacian_dirDeriv_eq_zero isOpen_ne (contDiffOn_invNorm_sub z)
    (fun y hy => laplacian_invNorm_sub hy) hx _

theorem contDiffAt_dipole (j : Fin 3) {z x : R3} (hx : x ≠ z) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (dipole j z) x := by
  have hne : x - z ≠ 0 := sub_ne_zero.2 hx
  have hnum : ContDiffAt ℝ n (fun y : R3 => z j - y j) x :=
    contDiffAt_const.sub (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff.contDiffAt
  exact hnum.div (((contDiffAt_norm ℝ hne).comp x (contDiffAt_id.sub contDiffAt_const)).pow 3)
    (pow_ne_zero 3 (norm_ne_zero_iff.2 hne))

/-- The gradient of the dipole field. -/
theorem fderiv_dipole_apply (j : Fin 3) {z x : R3} (hx : x ≠ z) (w : R3) :
    fderiv ℝ (dipole j z) x w =
      -w j / ‖x - z‖ ^ 3 - 3 * (z j - x j) * ⟪x - z, w⟫ / ‖x - z‖ ^ 5 := by
  have hne : x - z ≠ 0 := sub_ne_zero.2 hx
  have hr : 0 < ‖x - z‖ := norm_pos_iff.2 hne
  have heq : dipole j z = fun y => (z j - y j) * (invNorm (y - z)) ^ 3 := by
    funext y; simp [dipole, invNorm, div_eq_mul_inv, inv_pow]
  have h1 : HasFDerivAt (fun y : R3 => z j - y j) (-(EuclideanSpace.proj j : R3 →L[ℝ] ℝ)) x :=
    ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).hasFDerivAt (x := x)).const_sub (z j)
  have h2 := ((hasFDerivAt_invNorm hne).comp x ((hasFDerivAt_id x).sub_const z)).pow 3
  have h3 : HasFDerivAt (fun y : R3 => (z j - y j) * invNorm (y - z) ^ 3) _ x := h1.mul h2
  rw [heq, h3.fderiv]
  simp [invNorm, inner_sub_left]
  field_simp
  ring

theorem abs_dipole_le (j : Fin 3) (z x : R3) : |dipole j z x| ≤ 1 / ‖x - z‖ ^ 2 := by
  rcases eq_or_ne x z with rfl | hx
  · simp [dipole]
  have hr : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hc : |z j - x j| ≤ ‖x - z‖ := by
    have := PiLp.norm_apply_le (x - z) j
    rw [Real.norm_eq_abs, PiLp.sub_apply, abs_sub_comm] at this
    exact this
  rw [dipole, abs_div, abs_of_pos (by positivity : (0:ℝ) < ‖x - z‖ ^ 3), div_le_div_iff₀
    (by positivity) (by positivity)]
  nlinarith [pow_pos hr 2]

/-! ## The image dipole of a right-angle edge -/

/-- The dipole at `z` minus its image across the plane `{x_i = c}`. -/
noncomputable def edgeDipole (i : Fin 3) (c : ℝ) (j : Fin 3) (z x : R3) : ℝ :=
  dipole j z x - dipole j (coordReflect i c z) x

theorem norm_sub_coordReflect_of_eq {i : Fin 3} {c : ℝ} {x : R3} (z : R3) (hx : x i = c) :
    ‖x - coordReflect i c z‖ = ‖x - z‖ := by
  have := dist_coordReflect i c x z
  rw [coordReflect_eq_self_iff.2 hx] at this
  rwa [← dist_eq_norm, ← dist_eq_norm]

/-- The image kernel vanishes on the face `{x_i = c}`. -/
theorem edgeDipole_of_eq {i j : Fin 3} (hij : j ≠ i) {c : ℝ} (z : R3) {x : R3} (hx : x i = c) :
    edgeDipole i c j z x = 0 := by
  simp [edgeDipole, dipole, norm_sub_coordReflect_of_eq z hx, coordReflect_apply_ne hij]

theorem contDiffAt_edgeDipole (i : Fin 3) (c : ℝ) (j : Fin 3) {z x : R3} (h1 : x ≠ z)
    (h2 : x ≠ coordReflect i c z) {n : WithTop ℕ∞} : ContDiffAt ℝ n (edgeDipole i c j z) x :=
  (contDiffAt_dipole j h1).sub (contDiffAt_dipole j h2)

/-- The image kernel is harmonic off its two poles. -/
theorem laplacian_edgeDipole_eq_zero (i : Fin 3) (c : ℝ) (j : Fin 3) {z x : R3} (h1 : x ≠ z)
    (h2 : x ≠ coordReflect i c z) : Δ (edgeDipole i c j z) x = 0 := by
  have : edgeDipole i c j z = dipole j z - dipole j (coordReflect i c z) := rfl
  rw [this, ContDiffAt.laplacian_sub (contDiffAt_dipole j h1) (contDiffAt_dipole j h2),
    laplacian_dipole_eq_zero j h1, laplacian_dipole_eq_zero j h2, sub_zero]

theorem ne_coordReflect_of_eq {i : Fin 3} {c : ℝ} {x z : R3} (hx : x i = c) (hxz : x ≠ z) :
    x ≠ coordReflect i c z := by
  intro h
  apply hxz
  have := congrArg (coordReflect i c) h
  rwa [coordReflect_coordReflect, coordReflect_eq_self_iff.2 hx] at this

/-- **The normal derivative of the image kernel on the face `{x_i = c}`.** -/
theorem fderiv_edgeDipole_normal {i j : Fin 3} (hij : j ≠ i) {c : ℝ} {z x : R3}
    (hx : x i = c) (hxz : x ≠ z) :
    fderiv ℝ (edgeDipole i c j z) x (EuclideanSpace.single i 1) =
      6 * (z j - x j) * (z i - c) / ‖x - z‖ ^ 5 := by
  have hxz' := ne_coordReflect_of_eq hx hxz
  have : edgeDipole i c j z = dipole j z - dipole j (coordReflect i c z) := rfl
  rw [this, fderiv_sub ((contDiffAt_dipole j hxz (n := 1)).differentiableAt one_ne_zero)
    ((contDiffAt_dipole j hxz' (n := 1)).differentiableAt one_ne_zero),
    sub_apply, fderiv_dipole_apply j hxz, fderiv_dipole_apply j hxz',
    norm_sub_coordReflect_of_eq z hx]
  have hr : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  simp [EuclideanSpace.inner_single_right, coordReflect_apply_ne hij, hij, hx]
  field_simp
  ring

/-! ## Global smoothness of the cut-off kernel -/

theorem contDiff_mul_of_tsupport_subset {χ f : R3 → ℝ} {U : Set R3} (hU : IsOpen U)
    (hχ : ContDiff ℝ ∞ χ) (hf : ContDiffOn ℝ ∞ f U) (hs : tsupport χ ⊆ U) :
    ContDiff ℝ ∞ (fun x => χ x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
  · have hxs : x ∉ tsupport χ := fun h => hx (hs h)
    have h0 : (fun x => χ x * f x) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxs] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq h0

theorem contDiffOn_edgeDipole (i : Fin 3) (c : ℝ) (j : Fin 3) (z : R3) :
    ContDiffOn ℝ ∞ (edgeDipole i c j z) {x | x ≠ z ∧ x ≠ coordReflect i c z} := fun _ hx =>
  (contDiffAt_edgeDipole i c j hx.1 hx.2).contDiffWithinAt

/-- **The cut-off image kernel is `C^∞` on `ℝ³`** when the cut-off lives strictly below the pole
in the `j`-th coordinate (the pole and its image sit at height `z_j`). -/
theorem contDiff_cutoff_mul_edgeDipole {i j : Fin 3} (hij : j ≠ i) (c : ℝ) (z : R3)
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : ∀ x ∈ tsupport χ, x j < z j) :
    ContDiff ℝ ∞ (fun x => χ x * edgeDipole i c j z x) := by
  refine contDiff_mul_of_tsupport_subset (U := {x | x ≠ z ∧ x ≠ coordReflect i c z})
    (isOpen_ne.inter isOpen_ne) hχ (contDiffOn_edgeDipole i c j z) fun x hx => ?_
  have h := hs x hx
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · rw [h'] at h; exact lt_irrefl _ h
  · rw [h', coordReflect_apply_ne hij] at h; exact lt_irrefl _ h

end MathlibExt.Analysis.Scattering.EdgeDipoleImages3D
