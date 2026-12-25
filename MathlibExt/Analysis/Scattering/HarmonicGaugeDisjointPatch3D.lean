/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D

/-!
# Disjoint-patch Calderón data do not determine a conductivity: the harmonic gauge (SEP-RB)

Let `c > 0` be harmonic in the cube `Q_L` and equal to `1` at the boundary points of two disjoint
patches `V_D`, `V_N`. Then `γ = c²` and `γ = 1` have the same Dirichlet-to-Neumann data for inputs
on `V_D` and outputs on `V_N`. With nothing assumed about `γ` near the boundary, uniqueness from
disjoint patches is therefore false, also for patches on two **adjacent** faces.

The mechanism is due to Daudé, Kamran and Nicoleau (arXiv:1510.06559, Ann. Inst. Fourier 69
(2019); survey arXiv:1803.00910, Thm 2.1 / Prop 2.2 at `λ = 0`; arXiv:1701.09056): for `n = 3`
the conductivity equation of `c²` is the Laplace–Beltrami equation of the metric `c⁴ δ`, and the
conformal gauge `u = v / c` with `c` harmonic, `c = 1` on `Γ_D ∪ Γ_N`, gives the same disjoint
data as `δ`. This file is a formalization of that known counterexample in the weak `H¹` setting of
this library; it claims no new mathematics.

## Results

* `pairing_eq_of_harmonic_gauge`: the gauge. `c` of class `C³` on `ℝ³`, `c ≠ 0`, `γ = c²`,
  `Δ c = 0` in `Q_L`, `c = 1` at the boundary points of `V_D` and of `V_N`, `V_D ∩ V_N = ∅`.
  Generalises `SameFaceAffineLayerGauge3D.pairing_eq_of_gauge` (affine `√γ`) to harmonic `√γ`.
* `adjacent_face_harmonic_witness`: `√γ = 1 + e (x₀ - L/2)(x₁ - L/2)` in the closed box,
  `e = 1/(4L²)`, `γ ≠ 1` at the centre, and the data of `γ` and of `1` agree exactly on every
  pair of disjoint sets whose boundary points lie on the union of the faces `x₀ = L/2` and
  `x₁ = L/2`. So the patches may sit on two adjacent faces, or both on one of them.
* `witness_not_affine_on_boundary`: that `√γ` is affine on no part of `∂Q_L` that contains the
  four points `(0,0,L/2)`, `(L/4,0,L/2)`, `(0,L/4,L/2)`, `(L/4,L/4,L/2)`; in particular
  `witness_not_affineLayer`: `γ` satisfies `AffineLayer L σ m A γ s a l` for **no** `σ ≤ L/2`.
  This is the hypothesis of the adjacent-face uniqueness theorem of AH106a (`√γ` affine in a layer
  near the boundary) that the witness violates, so the two results agree.
* `disjoint_patch_not_unique_any_placement`: two disjoint balls on one face, on two adjacent faces,
  or on two opposite faces: in each placement exact data do not determine `γ`. The opposite-face
  case reuses `OppositeFaceAffineLayerGauge3D.opposite_face_gauge_witness` (#1292).

## Route

With `w = c u`, `γ = c²`, for `u ∈ H¹` and smooth `h` the pointwise identity
`∇(c u)·∇h - c² ∇u·∇(h/c) = ∇c · (u ∇h + h ∇u)` holds. Testing the weak gradient of `u` against
`h ∂ⱼc` turns the right side into `-∫ u h Δc` when `h` vanishes on `∂Q_L` (`gaugeForm_eq_zero`).
So `c u_γ` is weakly harmonic, has the trace of `g` (since `c = 1` on the source patch), and is the
`γ = 1` solution. The output side uses `c = 1` on the receiver patch, and the remaining boundary
term vanishes because `g h = 0` on `∂Q_L` (disjoint patches).

## What is not claimed

* `C³` instead of `C²` for `c`: the weak gradient identity of `H1Box3` is tested against `C²`
  functions, and the test function `h ∂ⱼ c` needs one more derivative of `c`.
* The opposite-face witness `1 + e cos(πx₀/L) cosh(πx₁/L)` of the brief is not formalized here; the
  opposite placement is covered by the affine-layer witness of #1292, a smaller class.
* Nothing about stability, or about classes between "affine layer" and "no restriction".
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D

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

/-! ## Small facts -/

theorem isoMat3_one : isoMat3 (fun _ : R3 => (1 : ℝ)) = fun _ => 1 := by
  funext x; simp [isoMat3]

theorem contDiff_gradVec {n : ℕ} {c : R3 → ℝ} (hc : ContDiff ℝ (n + 1) c) (j : Fin 3) :
    ContDiff ℝ n fun x => gradVec c x j :=
  (hc.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

theorem secondDeriv_eq_gradVec (c : R3 → ℝ) (x : R3) (j : Fin 3) :
    secondDeriv j c x = gradVec (fun y => gradVec c y j) x j := by
  simp [secondDeriv, gradVec, EuclideanSpace.basisFun_apply]

theorem laplacian_eq_sum_gradVec {c : R3 → ℝ} (hc : ContDiff ℝ 2 c) (x : R3) :
    Δ c x = ∑ j : Fin 3, gradVec (fun y => gradVec c y j) x j := by
  rw [laplacian_eq_sum_secondDeriv hc x]
  exact Finset.sum_congr rfl fun j _ => secondDeriv_eq_gradVec c x j

theorem integrable_h1c_mul_cont {L : ℝ} (U : H1Box3 L) (k : Fin 4) {f : R3 → ℝ}
    (hf : Continuous f) : Integrable (fun x => h1c U k x * f x) (μBox3 L) :=
  (memLp_h1c L U k).integrable_mul (memLp_two_μBox3_of_continuous L hf)

theorem vanishesBoxBdryR_mul {L : ℝ} {e : R3 → ℝ} (f : R3 → ℝ) (he : VanishesBoxBdryR L e) :
    VanishesBoxBdryR L fun x => e x * f x := fun k y hy => by
  obtain ⟨h1, h2⟩ := he k y hy
  simp [h1, h2]

/-! ## The gauge form `∫ ∇c · (u ∇h + h ∇u)` -/

section GaugeForm

variable {L : ℝ} (c : R3 → ℝ)

/-- The integrand `∇c · (u ∇h + h ∇u)`. -/
def gaugeDens (h : R3 → ℝ) (U : H1Box3 L) (x : R3) : ℝ :=
  ∑ j : Fin 3, gradVec c x j * (h1c U 0 x * gradVec h x j + h1c U j.succ x * h x)

/-- The gauge form `∫_Q ∇c · (u ∇h + h ∇u)`. -/
def gaugeForm (U : H1Box3 L) (h : R3 → ℝ) : ℝ := ∫ x, gaugeDens c h U x ∂(μBox3 L)

variable {c}

theorem gaugeDens_eq (h : R3 → ℝ) (U : H1Box3 L) (x : R3) :
    gaugeDens c h U x = ∑ j : Fin 3, (h1c U 0 x * (gradVec c x j * gradVec h x j) +
      h1c U j.succ x * (gradVec c x j * h x)) :=
  Finset.sum_congr rfl fun j _ => by ring

theorem integrable_gaugeDens (hc : ContDiff ℝ 2 c) {h : R3 → ℝ} (hh : ContDiff ℝ 1 h)
    (U : H1Box3 L) : Integrable (gaugeDens c h U) (μBox3 L) := by
  have hcj : ∀ j, Continuous fun x => gradVec c x j := fun j =>
    (contDiff_gradVec (n := 1) hc j).continuous
  have hhj : ∀ j, Continuous fun x => gradVec h x j := fun j =>
    (contDiff_gradVec (n := 0) hh j).continuous
  have : gaugeDens c h U = fun x => ∑ j : Fin 3, (h1c U 0 x * (gradVec c x j * gradVec h x j) +
      h1c U j.succ x * (gradVec c x j * h x)) := funext (gaugeDens_eq h U)
  rw [this]
  exact integrable_finsetSum _ fun j _ =>
    (integrable_h1c_mul_cont U 0 ((hcj j).mul (hhj j))).add
      (integrable_h1c_mul_cont U j.succ ((hcj j).mul hh.continuous))

theorem integrable_gaugeTerm (hc : ContDiff ℝ 2 c) {h : R3 → ℝ} (hh : ContDiff ℝ 1 h)
    (U : H1Box3 L) (j : Fin 3) :
    Integrable (fun x => h1c U 0 x * (gradVec c x j * gradVec h x j) +
      h1c U j.succ x * (gradVec c x j * h x)) (μBox3 L) :=
  (integrable_h1c_mul_cont U 0 (((contDiff_gradVec (n := 1) hc j).continuous).mul
    ((contDiff_gradVec (n := 0) hh j).continuous))).add
    (integrable_h1c_mul_cont U j.succ (((contDiff_gradVec (n := 1) hc j).continuous).mul
      hh.continuous))

/-- The gauge form as a sum of integrals against the coordinates of `U`. -/
theorem gaugeForm_eq_sum (hc : ContDiff ℝ 2 c) {h : R3 → ℝ} (hh : ContDiff ℝ 1 h)
    (U : H1Box3 L) : gaugeForm c U h = ∑ j : Fin 3,
      ((∫ x, (gradVec c x j * gradVec h x j) * h1c U 0 x ∂(μBox3 L)) +
        ∫ x, (gradVec c x j * h x) * h1c U j.succ x ∂(μBox3 L)) := by
  have hcj : ∀ j, Continuous fun x => gradVec c x j := fun j =>
    (contDiff_gradVec (n := 1) hc j).continuous
  have hhj : ∀ j, Continuous fun x => gradVec h x j := fun j =>
    (contDiff_gradVec (n := 0) hh j).continuous
  unfold gaugeForm
  have e0 : (∫ x, gaugeDens c h U x ∂(μBox3 L)) = ∫ x, ∑ j : Fin 3,
      (h1c U 0 x * (gradVec c x j * gradVec h x j) +
        h1c U j.succ x * (gradVec c x j * h x)) ∂(μBox3 L) :=
    integral_congr_ae (ae_of_all _ fun x => gaugeDens_eq h U x)
  rw [e0, integral_finsetSum _ fun j _ => integrable_gaugeTerm hc hh U j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have i1 : Integrable (fun x => h1c U 0 x * (gradVec c x j * gradVec h x j)) (μBox3 L) :=
    integrable_h1c_mul_cont U 0 ((hcj j).mul (hhj j))
  have i2 : Integrable (fun x => h1c U j.succ x * (gradVec c x j * h x)) (μBox3 L) :=
    integrable_h1c_mul_cont U j.succ ((hcj j).mul hh.continuous)
  rw [integral_add i1 i2]
  congr 1 <;> exact integral_congr_ae (ae_of_all _ fun x => by ring)

theorem continuous_gaugeForm (hc : ContDiff ℝ 2 c) {h : R3 → ℝ} (hh : ContDiff ℝ 1 h) :
    Continuous fun U : H1Box3 L => gaugeForm c U h := by
  have hcj : ∀ j, Continuous fun x => gradVec c x j := fun j =>
    (contDiff_gradVec (n := 1) hc j).continuous
  have hhj : ∀ j, Continuous fun x => gradVec h x j := fun j =>
    (contDiff_gradVec (n := 0) hh j).continuous
  simp only [gaugeForm_eq_sum hc hh]
  exact continuous_finsetSum _ fun j _ =>
    (continuous_integral_mul_h1c (memLp_two_μBox3_of_continuous L ((hcj j).mul (hhj j))) 0).add
      (continuous_integral_mul_h1c
        (memLp_two_μBox3_of_continuous L ((hcj j).mul hh.continuous)) j.succ)

theorem gaugeForm_sub (hc : ContDiff ℝ 2 c) {h : R3 → ℝ} (hh : ContDiff ℝ 1 h)
    (U V : H1Box3 L) : gaugeForm c (U - V) h = gaugeForm c U h - gaugeForm c V h := by
  unfold gaugeForm
  rw [← integral_sub (integrable_gaugeDens hc hh U) (integrable_gaugeDens hc hh V)]
  refine integral_congr_ae ?_
  filter_upwards [h1c_sub_ae L U V] with x hx
  simp only [gaugeDens, hx, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Integration by parts.** For `h` of class `C²` vanishing on `∂Q_L` and `c` of class `C³`,
`∫ ∇c · (u ∇h + h ∇u) = -∫ u h Δc`, so it is `0` when `c` is harmonic in `Q_L`. -/
theorem gaugeForm_eq_zero (hc : ContDiff ℝ 3 c) (hharm : ∀ x ∈ boxSetND b3 L, Δ c x = 0)
    (U : H1Box3 L) {e : R3 → ℝ} (he : ContDiff ℝ 2 e) (hb : VanishesBoxBdryR L e) :
    gaugeForm c U e = 0 := by
  have hc2 : ContDiff ℝ 2 c := hc.of_le (by norm_num)
  have hcj2 : ∀ j, ContDiff ℝ 2 fun x => gradVec c x j := fun j => contDiff_gradVec (n := 2) hc j
  set ψ : Fin 3 → R3 → ℝ := fun j x => e x * gradVec c x j with hψ
  have hψs : ∀ j, ContDiff ℝ 2 (ψ j) := fun j => he.mul (hcj2 j)
  have hψb : ∀ j, VanishesBoxBdryR L (ψ j) := fun j => vanishesBoxBdryR_mul _ hb
  have hgψ : ∀ j x, gradVec (ψ j) x j = e x * gradVec (fun y => gradVec c y j) x j +
      gradVec c x j * gradVec e x j := fun j x =>
    gradVec_mul (he.differentiable (by norm_num)) ((hcj2 j).differentiable (by norm_num)) x j
  -- the weak gradient identity, one coordinate at a time
  have hIBP : ∀ j, ∫ x, (h1c U 0 x * gradVec (ψ j) x j + h1c U j.succ x * ψ j x) ∂(μBox3 L) = 0 :=
    fun j => integral_weakGrad_eq_zero U (hψs j) (hψb j) j
  have hcont2 : ∀ j, Continuous fun x => gradVec (fun y => gradVec c y j) x j := fun j =>
    (contDiff_gradVec (n := 1) (hcj2 j) j).continuous
  have hint : ∀ j, Integrable (fun x => h1c U 0 x * gradVec (ψ j) x j +
      h1c U j.succ x * ψ j x) (μBox3 L) := fun j => by
    have h1 : Continuous fun x => gradVec (ψ j) x j :=
      (contDiff_gradVec (n := 1) (hψs j) j).continuous
    exact (integrable_h1c_mul_cont U 0 h1).add (integrable_h1c_mul_cont U j.succ (hψs j).continuous)
  have hsum : ∫ x, ∑ j : Fin 3, (h1c U 0 x * gradVec (ψ j) x j + h1c U j.succ x * ψ j x)
      ∂(μBox3 L) = 0 := by
    rw [integral_finsetSum _ fun j _ => hint j]
    exact Finset.sum_eq_zero fun j _ => hIBP j
  -- pointwise: the sum is the gauge density plus `u e Δc`
  have hpt : ∀ x, ∑ j : Fin 3, (h1c U 0 x * gradVec (ψ j) x j + h1c U j.succ x * ψ j x) =
      gaugeDens c e U x + h1c U 0 x * (e x * Δ c x) := fun x => by
    rw [laplacian_eq_sum_gradVec hc2 x, gaugeDens, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hgψ j x]
    simp only [hψ]
    ring
  have hzero : ∫ x, h1c U 0 x * (e x * Δ c x) ∂(μBox3 L) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hharm x hx, mul_zero, mul_zero]
  have hcont : Continuous fun x => e x * Δ c x := by
    have : (fun x => e x * Δ c x) = fun x => e x * ∑ j : Fin 3,
        gradVec (fun y => gradVec c y j) x j := funext fun x => by rw [laplacian_eq_sum_gradVec hc2]
    rw [this]
    exact he.continuous.mul (continuous_finsetSum _ fun j _ => hcont2 j)
  simp only [hpt] at hsum
  rw [integral_add (integrable_gaugeDens hc2 (he.of_le (by norm_num)) U)
    (integrable_h1c_mul_cont U 0 hcont), hzero, add_zero] at hsum
  exact hsum

/-- The boundary term of two smooth functions with `g h = 0` on `∂Q_L` vanishes. -/
theorem gaugeForm_embH1_eq_zero (hL : 0 < L) (hc : ContDiff ℝ 3 c)
    (hharm : ∀ x ∈ boxSetND b3 L, Δ c x = 0) {g h : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 2 h) (hgh : VanishesBoxBdryR L fun x => g x * h x) :
    gaugeForm c (embH1 L hL g (hg.of_le (by norm_num))) h = 0 := by
  have h1 : ContDiff ℝ 1 fun _ : R3 => (1 : ℝ) := contDiff_const
  have hz := gaugeForm_eq_zero hc hharm (embH1 L hL (fun _ => (1 : ℝ)) h1) (hg.mul hh) hgh
  rw [← hz]
  refine integral_congr_ae ?_
  filter_upwards [h1c_embH1_ae hL (hg.of_le (by norm_num)), h1c_embH1_ae hL h1] with x hG hO
  simp only [gaugeDens, hG.1, hO.1, fun j => hG.2 j, fun j => hO.2 j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gradVec_mul (hg.differentiable (by norm_num)) (hh.differentiable (by norm_num)),
    show gradVec (fun _ : R3 => (1 : ℝ)) x j = 0 by simp [gradVec]]
  ring

/-- The gauge form vanishes on `H¹₀(Q_L)` in its first slot. -/
theorem gaugeForm_eq_zero_of_mem (hL : 0 < L) (hc : ContDiff ℝ 3 c)
    (hharm : ∀ x ∈ boxSetND b3 L, Δ c x = 0) {h : R3 → ℝ} (hh : ContDiff ℝ 2 h)
    {U : H1Box3 L} (hU : U ∈ H10Box3 L hL) : gaugeForm c U h = 0 := by
  refine H10Box3_closed_prop hL (P := fun U => gaugeForm c U h = 0)
    (isClosed_eq (continuous_gaugeForm (hc.of_le (by norm_num)) (hh.of_le (by norm_num)))
      continuous_const) (fun e he hb => ?_) U hU
  exact gaugeForm_embH1_eq_zero hL hc hharm he hh (vanishesBoxBdryR_mul _ hb)

end GaugeForm

/-! ## Change of unknown `w = c u` -/

theorem invC {c : R3 → ℝ} (hc : ContDiff ℝ 2 c) (hne : ∀ x, c x ≠ 0) :
    ContDiff ℝ 2 fun x => (c x)⁻¹ :=
  hc.inv hne

section Change

variable {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {c γ : R3 → ℝ}

/-- **Change of unknown.** `∫ ∇(c u)·∇h = ∫ c² ∇u·∇(h/c) + ∫ ∇c·(u∇h + h∇u)`. -/
theorem bilin_mul_gauge (hc : ContDiff ℝ 2 c) (hne : ∀ x, c x ≠ 0) (hsq : ∀ x, γ x = c x ^ 2)
    (U : H1Box3 L) {h : R3 → ℝ} (hh : ContDiff ℝ 1 h) :
    h1AnisoBilin L (fun _ => 1) (h1MulSmooth L hc U) (embH1 L hL h hh) =
      h1AnisoBilin L (isoMat3 γ) U (h1MulSmooth L (invC hc hne) (embH1 L hL h hh)) +
        gaugeForm c U h := by
  rw [← sub_eq_iff_eq_add, h1AnisoBilin_one_eq, bilin_iso_eq, gaugeForm,
    ← integral_sub (integrable_gradDot L _ _) (integrable_gaugeDens hc hh U)]
  refine integral_congr_ae ?_
  filter_upwards [h1c_h1MulSmooth_ae L hc U, h1c_h1MulSmooth_ae L (invC hc hne) (embH1 L hL h hh),
    h1c_embH1_ae hL hh] with x h1 h2 h3
  have hs := hne x
  simp only [gaugeDens, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1.2, h2.2, h3.1, h3.2, gradVec_inv hc hne, hsq]
  field_simp
  ring

include hL in
/-- `c u_γ` is weakly harmonic. -/
theorem mul_lift_harmonic (hc : ContDiff ℝ 3 c) (hne : ∀ x, c x ≠ 0) (hsq : ∀ x, γ x = c x ^ 2)
    (hharm : ∀ x ∈ boxSetND b3 L, Δ c x = 0) (hγ : Continuous γ)
    (hb : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) (hb₁ : c_min ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ C_max)
    (G : H1Box3 L) :
    ∀ f ∈ H10Box3 L hL, h1AnisoBilin L (isoMat3 fun _ => (1 : ℝ))
      (h1MulSmooth L (hc.of_le (by norm_num))
        (weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) G))
      f = 0 := by
  have hc2 : ContDiff ℝ 2 c := hc.of_le (by norm_num)
  refine H10Box3_closed_prop hL
    (isClosed_eq (continuous_h1AnisoBilin_right hc_min (continuous_isoMat3 continuous_const)
      (isAnisoElliptic_isoMat3 (fun _ => hb₁)) _) continuous_const) fun e he hbd => ?_
  rw [isoMat3_one, bilin_mul_gauge hL hc2 hne hsq _ (he.of_le (by norm_num)),
    weakAnisoDirichletLift_harmonic hL hc_min _ _ G _
      (h1MulSmooth_mem_H10 hL _ (embH1_mem_H10Box3 hL he hbd)),
    gaugeForm_eq_zero hc hharm _ he hbd, add_zero]

end Change

/-! ## The gauge -/

section Gauge

variable {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {c γ : R3 → ℝ}

include hL in
/-- **The harmonic gauge** (Daudé–Kamran–Nicoleau, `λ = 0`). Let `c` be `C³`, nowhere zero,
harmonic in `Q_L`, equal to `1` at the boundary points of the disjoint sets `V_D` and `V_N`, and
`γ = c²`. Then `γ` and `1` have the same data for inputs on `V_D` and outputs on `V_N`. -/
theorem pairing_eq_of_harmonic_gauge (hc : ContDiff ℝ 3 c) (hne : ∀ x, c x ≠ 0)
    (hsq : ∀ x, γ x = c x ^ 2) (hharm : ∀ x ∈ boxSetND b3 L, Δ c x = 0) (hγ : Continuous γ)
    (hb : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) (hb₁ : ∀ _ : R3, c_min ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ C_max)
    {V_D V_N : Set R3} (hDN : Disjoint V_D V_N)
    (hD : ∀ x ∈ V_D, IsBoxBdryPoint L x → c x = 1)
    (hN : ∀ x ∈ V_N, IsBoxBdryPoint L x → c x = 1)
    {g h : R3 → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (hgD : VanishesOffPatch L V_D g)
    (hhN : VanishesOffPatch L V_N h) :
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
        (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL h (contDiff_one_of_top hh)) =
      weakAnisoDtNPairing hL hc_min (continuous_isoMat3 (continuous_const (y := (1 : ℝ))))
        (isAnisoElliptic_isoMat3 hb₁)
        (embH1 L hL g (contDiff_one_of_top hg)) (embH1 L hL h (contDiff_one_of_top hh)) := by
  have hc2 : ContDiff ℝ 2 c := hc.of_le (by norm_num)
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hh2 : ContDiff ℝ 2 h := hh.of_le (by simp)
  have hi := invC hc2 hne
  set G := embH1 L hL g (contDiff_one_of_top hg)
  set H := embH1 L hL h (contDiff_one_of_top hh)
  set U := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) G
  set W := h1MulSmooth L hc2 U
  -- `W - G` has zero trace: `c = 1` where `g ≠ 0` on the boundary
  have htr : W - G ∈ H10Box3 L hL := by
    have h1 : W - h1MulSmooth L hc2 G ∈ H10Box3 L hL := by
      rw [← h1MulSmooth_sub]
      exact h1MulSmooth_mem_H10 hL hc2 (weakAnisoDirichletLift_sub_mem hL hc_min _ _ G)
    have h2 : h1MulSmooth L hc2 G - G ∈ H10Box3 L hL := by
      rw [h1MulSmooth_embH1 hL hc2, ← embH1_sub]
      refine embH1_mem_H10Box3 hL ((hc2.mul hg2).sub hg2) (vanishesBoxBdryR_of hL fun x hx => ?_)
      by_cases hxD : x ∈ V_D
      · simp [hD x hxD hx]
      · simp [vanishesOffPatch_apply hgD hx hxD]
    have := Submodule.add_mem _ h1 h2
    simpa using this
  -- so `W` is the `γ = 1` solution
  have hW : W = weakAnisoDirichletLift hL hc_min (continuous_isoMat3 continuous_const)
      (isAnisoElliptic_isoMat3 hb₁) G :=
    weakAnisoDirichletLift_unique hL hc_min _ _ htr
      (mul_lift_harmonic hL hc_min hc hne hsq hharm hγ hb (hb₁ 0) G)
  -- the output side
  have e₂ : h1MulSmooth L hi H - H ∈ H10Box3 L hL := by
    rw [h1MulSmooth_embH1 hL hi, ← embH1_sub]
    refine embH1_mem_H10Box3 hL ((hi.mul hh2).sub hh2) (vanishesBoxBdryR_of hL fun x hx => ?_)
    by_cases hxN : x ∈ V_N
    · simp [hN x hxN hx]
    · simp [vanishesOffPatch_apply hhN hx hxN]
  have p₂ : h1AnisoBilin L (isoMat3 γ) U (h1MulSmooth L hi H) = h1AnisoBilin L (isoMat3 γ) U H := by
    have := weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγ)
      (isAnisoElliptic_isoMat3 hb) G _ e₂
    rw [h1AnisoBilin_sub_right hc_min (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)] at this
    linarith
  -- the boundary term
  have hgh : VanishesBoxBdryR L fun x => g x * h x := vanishesBoxBdryR_of hL fun x hx => by
    by_cases hxD : x ∈ V_D
    · have hxN : x ∉ V_N := Set.disjoint_left.1 hDN hxD
      simp [vanishesOffPatch_apply hhN hx hxN]
    · simp [vanishesOffPatch_apply hgD hx hxD]
  have hgf : gaugeForm c U h = 0 := by
    have hsplit : U = (U - G) + G := by abel
    have e1 := gaugeForm_eq_zero_of_mem hL hc hharm hh2
      (weakAnisoDirichletLift_sub_mem hL hc_min (continuous_isoMat3 hγ)
        (isAnisoElliptic_isoMat3 hb) G)
    rw [gaugeForm_sub hc2 (hh.of_le (by simp))] at e1
    have e2 : gaugeForm c G h = 0 := gaugeForm_embH1_eq_zero hL hc hharm hg2 hh2 hgh
    linarith
  have key := bilin_mul_gauge hL hc2 hne hsq U (contDiff_one_of_top hh)
  unfold weakAnisoDtNPairing
  rw [← hW, isoMat3_one]
  change h1AnisoBilin L (isoMat3 γ) U H = h1AnisoBilin L (fun _ => 1) W H
  rw [key, p₂, hgf, add_zero]

include hL in
/-- The gauge in the form of the data hypothesis of the earlier rungs: exact agreement. -/
theorem localDtNClose_zero_of_harmonic_gauge (hc : ContDiff ℝ 3 c) (hne : ∀ x, c x ≠ 0)
    (hsq : ∀ x, γ x = c x ^ 2) (hharm : ∀ x ∈ boxSetND b3 L, Δ c x = 0) (hγ : Continuous γ)
    (hb : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) (hb₁ : ∀ _ : R3, c_min ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ C_max)
    {V_D V_N : Set R3} (hDN : Disjoint V_D V_N)
    (hD : ∀ x ∈ V_D, IsBoxBdryPoint L x → c x = 1)
    (hN : ∀ x ∈ V_N, IsBoxBdryPoint L x → c x = 1) :
    LocalDtNClose hL hc_min (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
      (continuous_isoMat3 (continuous_const (y := (1 : ℝ)))) (isAnisoElliptic_isoMat3 hb₁)
      V_D V_N 0 := by
  intro g h hg hh hgD hhN
  rw [pairing_eq_of_harmonic_gauge hL hc_min hc hne hsq hharm hγ hb hb₁ hDN hD hN hg hh hgD hhN]
  simp

end Gauge

/-! ## A smooth clamp

The witness `1 + e (x₀ - L/2)(x₁ - L/2)` is only positive near the box, while the library's
conductivities are defined and bounded on all of `ℝ³`. A smooth clamp, equal to the identity on
`[1/2, 2]`, makes it so without changing it near the closed box. -/

section Clamp

/-- Lower clamp: `t` for `t ≥ 1/2`, at least `1/4`. -/
def lowClamp (t : ℝ) : ℝ := 1 / 4 + (t - 1 / 4) * Real.smoothTransition (4 * (t - 1 / 4))

/-- Upper clamp: `s` for `s ≤ 2`, at most `3`. -/
def highClamp (s : ℝ) : ℝ := 3 - (3 - s) * Real.smoothTransition (3 - s)

/-- The smooth clamp: the identity on `[1/2, 2]`, values in `[1/4, 3]`. -/
def softClamp (t : ℝ) : ℝ := highClamp (lowClamp t)

theorem contDiff_softClamp : ContDiff ℝ ∞ softClamp := by
  have hS : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hl : ContDiff ℝ ∞ lowClamp :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).mul
      (hS.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have hh : ContDiff ℝ ∞ highClamp :=
    contDiff_const.sub ((contDiff_const.sub contDiff_id).mul
      (hS.comp (contDiff_const.sub contDiff_id)))
  exact hh.comp hl

theorem lowClamp_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : lowClamp t = t := by
  unfold lowClamp
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem le_lowClamp (t : ℝ) : 1 / 4 ≤ lowClamp t := by
  unfold lowClamp
  rcases le_or_gt t (1 / 4) with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  · have := Real.smoothTransition.nonneg (4 * (t - 1 / 4))
    nlinarith

theorem highClamp_of_le {s : ℝ} (hs : s ≤ 2) : highClamp s = s := by
  unfold highClamp
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem highClamp_le (s : ℝ) : highClamp s ≤ 3 := by
  unfold highClamp
  rcases le_or_gt 3 s with hs | hs
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  · have := Real.smoothTransition.nonneg (3 - s)
    nlinarith

theorem le_highClamp {s : ℝ} (hs : 1 / 4 ≤ s) : 1 / 4 ≤ highClamp s := by
  unfold highClamp
  rcases le_or_gt 3 s with h3 | h3
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num
  · have := Real.smoothTransition.le_one (3 - s)
    nlinarith

theorem softClamp_eq {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 2) : softClamp t = t := by
  rw [softClamp, lowClamp_of_ge h1, highClamp_of_le h2]

theorem softClamp_bnd (t : ℝ) : 1 / 4 ≤ softClamp t ∧ softClamp t ≤ 3 :=
  ⟨le_highClamp (le_lowClamp t), highClamp_le _⟩

end Clamp

/-! ## The adjacent-face witness -/

section Witness

variable {L : ℝ}

/-- The coefficient `e = 1/(4L²)`. -/
def wCoef (L : ℝ) : ℝ := 1 / (4 * L ^ 2)

/-- The harmonic polynomial `1 + e (x₀ - L/2)(x₁ - L/2)`: equal to `1` on the faces `x₀ = L/2`
and `x₁ = L/2`. -/
def cPoly (L : ℝ) (x : R3) : ℝ := 1 + wCoef L * ((x 0 - L / 2) * (x 1 - L / 2))

/-- The witness `√γ`: `cPoly` clamped smoothly away from the box. -/
def cW (L : ℝ) (x : R3) : ℝ := softClamp (cPoly L x)

/-- The witness conductivity `γ = cW²`. -/
def γW (L : ℝ) (x : R3) : ℝ := cW L x ^ 2

theorem contDiff_coord (k : Fin 3) : ContDiff ℝ ∞ fun x : R3 => x k :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff

theorem contDiff_cPoly (L : ℝ) : ContDiff ℝ ∞ (cPoly L) :=
  contDiff_const.add (contDiff_const.mul (((contDiff_coord 0).sub contDiff_const).mul
    ((contDiff_coord 1).sub contDiff_const)))

theorem contDiff_cW (L : ℝ) : ContDiff ℝ ∞ (cW L) := contDiff_softClamp.comp (contDiff_cPoly L)

theorem cW_bnd (L : ℝ) (x : R3) : 1 / 4 ≤ cW L x ∧ cW L x ≤ 3 := softClamp_bnd _

theorem cW_ne_zero (L : ℝ) (x : R3) : cW L x ≠ 0 := by
  have := (cW_bnd L x).1; positivity

theorem γW_bnd (L : ℝ) (x : R3) : 1 / 16 ≤ γW L x ∧ γW L x ≤ 9 := by
  obtain ⟨h1, h2⟩ := cW_bnd L x
  unfold γW
  constructor <;> nlinarith

theorem one_bnd (_ : R3) : (1 / 16 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 9 := by norm_num

theorem continuous_γW (L : ℝ) : Continuous (γW L) := ((contDiff_cW L).continuous).pow 2

/-- On the closed box `|e (x₀ - L/2)(x₁ - L/2)| ≤ 1/4`. -/
theorem cPoly_bnd (hL : 0 < L) {x : R3} (hx : x ∈ closedBox L) :
    3 / 4 ≤ cPoly L x ∧ cPoly L x ≤ 5 / 4 := by
  have h0 := abs_le.1 (hx 0)
  have h1 := abs_le.1 (hx 1)
  have hL2 : 0 < L ^ 2 := by positivity
  have hP : |(x 0 - L / 2) * (x 1 - L / 2)| ≤ L ^ 2 := by
    rw [abs_mul]
    have a0 : |x 0 - L / 2| ≤ L := abs_le.2 ⟨by linarith, by linarith⟩
    have a1 : |x 1 - L / 2| ≤ L := abs_le.2 ⟨by linarith, by linarith⟩
    calc |x 0 - L / 2| * |x 1 - L / 2| ≤ L * L :=
          mul_le_mul a0 a1 (abs_nonneg _) hL.le
      _ = L ^ 2 := by ring
  have hw : wCoef L * |(x 0 - L / 2) * (x 1 - L / 2)| ≤ 1 / 4 := by
    unfold wCoef
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have hwpos : 0 < wCoef L := by unfold wCoef; positivity
  have habs := abs_le.1 (show |wCoef L * ((x 0 - L / 2) * (x 1 - L / 2))| ≤ 1 / 4 by
    rw [abs_mul, abs_of_pos hwpos]; exact hw)
  unfold cPoly
  constructor <;> linarith [habs.1, habs.2]

theorem cW_eq_cPoly (hL : 0 < L) {x : R3} (hx : x ∈ closedBox L) : cW L x = cPoly L x := by
  obtain ⟨h1, h2⟩ := cPoly_bnd hL hx
  exact softClamp_eq (by linarith) (by linarith)

theorem sqrt_γW (hL : 0 < L) {x : R3} (hx : x ∈ closedBox L) : √(γW L x) = cPoly L x := by
  rw [γW, Real.sqrt_sq (by linarith [(cW_bnd L x).1]), cW_eq_cPoly hL hx]

/-- The first derivatives of `cPoly`. -/
theorem gradVec_cPoly (L : ℝ) (y : R3) (j : Fin 3) :
    gradVec (cPoly L) y j = wCoef L * ((y 0 - L / 2) * (EuclideanSpace.single j (1 : ℝ)) 1 +
      (y 1 - L / 2) * (EuclideanSpace.single j (1 : ℝ)) 0) := by
  set P0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
  set P1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
  have h0 : HasFDerivAt (fun y : R3 => y 0 - L / 2) P0 y := P0.hasFDerivAt.sub_const _
  have h1 : HasFDerivAt (fun y : R3 => y 1 - L / 2) P1 y := P1.hasFDerivAt.sub_const _
  have hd : HasFDerivAt (cPoly L)
      (wCoef L • ((y 0 - L / 2) • P1 + (y 1 - L / 2) • P0)) y :=
    ((h0.mul h1).const_mul (wCoef L)).const_add 1
  unfold gradVec
  rw [hd.fderiv]
  simp [P0, P1, mul_add, mul_ite]

/-- `cPoly` is harmonic on all of `ℝ³`. -/
theorem laplacian_cPoly (L : ℝ) (x : R3) : Δ (cPoly L) x = 0 := by
  rw [laplacian_eq_sum_gradVec ((contDiff_cPoly L).of_le (by simp)) x]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hf : (fun y => gradVec (cPoly L) y j) = fun y => wCoef L *
      ((y 0 - L / 2) * (EuclideanSpace.single j (1 : ℝ)) 1 +
        (y 1 - L / 2) * (EuclideanSpace.single j (1 : ℝ)) 0) :=
    funext fun y => gradVec_cPoly L y j
  set s1 := (EuclideanSpace.single j (1 : ℝ)) 1
  set s0 := (EuclideanSpace.single j (1 : ℝ)) 0
  set P0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
  set P1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
  have hd : HasFDerivAt (fun y : R3 => wCoef L * ((y 0 - L / 2) * s1 + (y 1 - L / 2) * s0))
      (wCoef L • (s1 • P0 + s0 • P1)) x := by
    have h0 : HasFDerivAt (fun y : R3 => (y 0 - L / 2) * s1) (s1 • P0) x := by
      simpa [P0] using (P0.hasFDerivAt.sub_const (L / 2)).mul_const s1
    have h1 : HasFDerivAt (fun y : R3 => (y 1 - L / 2) * s0) (s0 • P1) x := by
      simpa [P1] using (P1.hasFDerivAt.sub_const (L / 2)).mul_const s0
    exact (h0.add h1).const_mul (wCoef L)
  rw [hf]
  unfold gradVec
  rw [hd.fderiv]
  simp only [s1, s0, P0, P1]
  fin_cases j <;> simp

theorem boxSetND_subset_closedBox (L : ℝ) : boxSetND b3 L ⊆ closedBox L := fun x hx k => by
  have := hx k
  simp only [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one,
    one_mul, Set.mem_Ioc] at this
  exact abs_le.2 ⟨by linarith [this.1], this.2⟩

/-- The clamped witness is harmonic in the box (it equals `cPoly` near the closed box). -/
theorem laplacian_cW (hL : 0 < L) {x : R3} (hx : x ∈ closedBox L) : Δ (cW L) x = 0 := by
  have hO : IsOpen {y : R3 | 1 / 2 < cPoly L y ∧ cPoly L y < 2} :=
    (isOpen_lt continuous_const (contDiff_cPoly L).continuous).inter
      (isOpen_lt (contDiff_cPoly L).continuous continuous_const)
  have hxO : x ∈ {y : R3 | 1 / 2 < cPoly L y ∧ cPoly L y < 2} := by
    obtain ⟨h1, h2⟩ := cPoly_bnd hL hx
    exact ⟨by linarith, by linarith⟩
  have hev : cW L =ᶠ[𝓝 x] cPoly L :=
    Filter.mem_of_superset (hO.mem_nhds hxO) fun y hy =>
      softClamp_eq (le_of_lt hy.1) (le_of_lt hy.2)
  rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_cPoly]

/-- **The adjacent-face witness.** `√γ = 1 + e (x₀ - L/2)(x₁ - L/2)` on the closed box,
`e = 1/(4L²)`; `γ ≠ 1` at the centre; and the data of `γ` and of the constant `1` agree exactly on
every pair of disjoint sets whose boundary points lie on the union of the two adjacent faces
`x₀ = L/2` and `x₁ = L/2`. -/
theorem adjacent_face_harmonic_witness (hL : 0 < L) :
    (∀ x ∈ closedBox L, √(γW L x) = 1 + wCoef L * ((x 0 - L / 2) * (x 1 - L / 2))) ∧
      γW L 0 ≠ 1 ∧
      ∀ V_D V_N : Set R3, Disjoint V_D V_N →
        (∀ x ∈ V_D, IsBoxBdryPoint L x → x 0 = L / 2 ∨ x 1 = L / 2) →
        (∀ x ∈ V_N, IsBoxBdryPoint L x → x 0 = L / 2 ∨ x 1 = L / 2) →
        LocalDtNClose hL (by norm_num : (0 : ℝ) < 1 / 16) (continuous_isoMat3 (continuous_γW L))
          (isAnisoElliptic_isoMat3 (γW_bnd L))
          (continuous_isoMat3 (continuous_const (y := (1 : ℝ)))) (isAnisoElliptic_isoMat3 one_bnd)
          V_D V_N 0 := by
  have h0 : (0 : R3) ∈ closedBox L := fun k => by simpa using (by positivity : (0 : ℝ) ≤ L / 2)
  refine ⟨fun x hx => sqrt_γW hL hx, fun he => ?_, fun V_D V_N hDN hD hN => ?_⟩
  · have hc := cW_eq_cPoly hL h0
    have hpos : 0 < wCoef L := by unfold wCoef; positivity
    have hv : cPoly L 0 = 1 + wCoef L * (L / 2) ^ 2 := by
      have e0 : (0 : R3) 0 = 0 := rfl
      have e1 : (0 : R3) 1 = 0 := rfl
      rw [cPoly, e0, e1]; ring
    have hgt : 1 < cW L 0 := by rw [hc, hv]; nlinarith [sq_nonneg (L / 2), pow_pos hL 2]
    have : γW L 0 > 1 := by unfold γW; nlinarith
    linarith
  · have hface : ∀ x, IsBoxBdryPoint L x → (x 0 = L / 2 ∨ x 1 = L / 2) → cW L x = 1 :=
      fun x hx h => by
        rw [cW_eq_cPoly hL hx.1, cPoly]
        rcases h with h | h <;> simp [h]
    exact localDtNClose_zero_of_harmonic_gauge hL _ ((contDiff_cW L).of_le (by simp))
      (cW_ne_zero L) (fun x => rfl)
      (fun x hx => laplacian_cW hL (boxSetND_subset_closedBox L hx)) (continuous_γW L)
      (γW_bnd L) one_bnd hDN (fun x hx hb => hface x hb (hD x hx hb))
      (fun x hx hb => hface x hb (hN x hx hb))

/-! ### The witness is not an affine layer -/

/-- Four boundary points on the face `x₂ = L/2`. -/
def qa (L : ℝ) : R3 := !₂[0, 0, L / 2]
def qb (L : ℝ) : R3 := !₂[L / 4, 0, L / 2]
def qc (L : ℝ) : R3 := !₂[0, L / 4, L / 2]
def qd (L : ℝ) : R3 := !₂[L / 4, L / 4, L / 2]

theorem isBoxBdryPoint_top (hL : 0 < L) {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ L / 4) (hv : 0 ≤ v)
    (hv' : v ≤ L / 4) : IsBoxBdryPoint L !₂[u, v, L / 2] := by
  refine ⟨fun k => ?_, 2, ?_⟩
  · fin_cases k <;> simp [abs_of_nonneg hu, abs_of_nonneg hv,
      abs_of_pos (by positivity : (0 : ℝ) < L / 2)] <;> linarith
  · simp [abs_of_pos (by positivity : (0 : ℝ) < L / 2)]

/-- The mixed second difference of `cPoly` on the four points is `1/64`, while that of any affine
function is `0`. -/
theorem cPoly_mixed (hL : 0 < L) :
    cPoly L (qd L) - cPoly L (qb L) - cPoly L (qc L) + cPoly L (qa L) = 1 / 64 := by
  simp [cPoly, qa, qb, qc, qd, wCoef]
  field_simp
  ring

theorem affine_mixed (a : ℝ) (l : Fin 3 → ℝ) :
    (a + ∑ j, l j * (qd L) j) - (a + ∑ j, l j * (qb L) j) - (a + ∑ j, l j * (qc L) j) +
      (a + ∑ j, l j * (qa L) j) = 0 := by
  simp [qa, qb, qc, qd, Fin.sum_univ_three]
  ring

/-- **The witness violates the affine-layer hypothesis.** `√γ` is affine on no set of boundary
points containing `(0,0,L/2)`, `(L/4,0,L/2)`, `(0,L/4,L/2)` and `(L/4,L/4,L/2)`. -/
theorem witness_not_affine_on_boundary (hL : 0 < L) (a : ℝ) (l : Fin 3 → ℝ) :
    ¬ ∀ x, IsBoxBdryPoint L x → √(γW L x) = a + ∑ j, l j * x j := by
  intro H
  have hL4 : (0 : ℝ) ≤ L / 4 := by positivity
  have ba := isBoxBdryPoint_top hL le_rfl hL4 le_rfl hL4
  have bb := isBoxBdryPoint_top hL hL4 le_rfl le_rfl hL4
  have bc := isBoxBdryPoint_top hL le_rfl hL4 hL4 le_rfl
  have bd := isBoxBdryPoint_top hL hL4 le_rfl hL4 le_rfl
  have ea := (sqrt_γW hL ba.1).symm.trans (H _ ba)
  have eb := (sqrt_γW hL bb.1).symm.trans (H _ bb)
  have ec := (sqrt_γW hL bc.1).symm.trans (H _ bc)
  have ed := (sqrt_γW hL bd.1).symm.trans (H _ bd)
  have h1 := cPoly_mixed hL
  have h2 := affine_mixed (L := L) a l
  simp only [qa, qb, qc, qd] at h1 h2
  rw [ea, eb, ec, ed] at h1
  linarith

/-- **So the witness is in no class `AffineLayer L σ m A`, `σ ≤ L/2`, `0 < m`**: the hypothesis
`√γ = a + l · x` near the boundary of AH106a's adjacent-face uniqueness theorem fails for it, and
that is the only hypothesis it fails (it is smooth, bounded above and below, and the patches are on
adjacent faces with disjoint closures). -/
theorem witness_not_affineLayer (hL : 0 < L) {σ m A a : ℝ} {l : Fin 3 → ℝ} {s : R3 → ℝ}
    (hσ : σ ≤ L / 2) (hm : 0 < m) : ¬ AffineLayer L σ m A (γW L) s a l := by
  intro h
  refine witness_not_affine_on_boundary hL a l fun x hx => ?_
  have hsup : supNorm3 x = L / 2 := supNorm3_of_bdry hx
  have hs : s x = √(γW L x) := by
    rw [h.sq x, Real.sqrt_sq (hm.le.trans (h.bnd x).1)]
  rw [← hs]
  exact h.eq x (hsup ▸ hσ) hsup.le

/-! ### Concrete patches -/

/-- The centre of the face `x₁ = L/2`. -/
def qN1 (L : ℝ) : R3 := !₂[0, L / 2, 0]

theorem face1_of_mem_ball (hL : 0 < L) {x : R3} (hx : x ∈ ball (qN1 L) (L / 8))
    (hb : IsBoxBdryPoint L x) : x 1 = L / 2 := by
  obtain ⟨hle, k, hk⟩ := hb
  have h0 := abs_lt.1 (abs_sub_lt_of_mem_ball hx 0)
  have h1 := abs_lt.1 (abs_sub_lt_of_mem_ball hx 1)
  have h2 := abs_lt.1 (abs_sub_lt_of_mem_ball hx 2)
  have q0 : (qN1 L) 0 = 0 := rfl
  have q1 : (qN1 L) 1 = L / 2 := rfl
  have q2 : (qN1 L) 2 = 0 := rfl
  rw [q0] at h0
  rw [q1] at h1
  rw [q2] at h2
  fin_cases k
  · simp only [Fin.zero_eta] at hk
    have := abs_lt.2 (⟨by linarith [h0.1], by linarith [h0.2]⟩ : -(L / 2) < x 0 ∧ x 0 < L / 2)
    linarith
  · simp only [Fin.mk_one] at hk
    rcases abs_eq (by linarith : (0 : ℝ) ≤ L / 2) |>.1 hk with h | h
    · exact h
    · linarith [h1.1]
  · simp only [Fin.reduceFinMk] at hk
    have := abs_lt.2 (⟨by linarith [h2.1], by linarith [h2.2]⟩ : -(L / 2) < x 2 ∧ x 2 < L / 2)
    linarith

theorem disjoint_qP_qN1 (hL : 0 < L) : Disjoint (ball (qP L) (L / 8)) (ball (qN1 L) (L / 8)) := by
  refine Set.disjoint_left.2 fun x hD hN => ?_
  have h1 := abs_lt.1 (abs_sub_lt_of_mem_ball hD 0)
  have h2 := abs_lt.1 (abs_sub_lt_of_mem_ball hN 0)
  simp [qP, qN1] at h1 h2
  linarith [h1.1, h2.2]

/-- Exact data on a ball pair determine `γ`, among continuous conductivities with values in
`[1/16, 9]`. -/
def DataDetermine (L : ℝ) (hL : 0 < L) (V_D V_N : Set R3) : Prop :=
  ∀ (γ₁ γ₂ : R3 → ℝ) (h₁ : Continuous γ₁) (h₂ : Continuous γ₂)
    (b₁ : ∀ x, 1 / 16 ≤ γ₁ x ∧ γ₁ x ≤ 9) (b₂ : ∀ x, 1 / 16 ≤ γ₂ x ∧ γ₂ x ≤ 9),
    LocalDtNClose hL (by norm_num : (0 : ℝ) < 1 / 16) (continuous_isoMat3 h₁)
      (isAnisoElliptic_isoMat3 b₁) (continuous_isoMat3 h₂) (isAnisoElliptic_isoMat3 b₂)
      V_D V_N 0 → ∀ x ∈ closedBox L, γ₁ x = γ₂ x

theorem not_dataDetermine_of_witness (hL : 0 < L) {V_D V_N : Set R3} (hDN : Disjoint V_D V_N)
    (hD : ∀ x ∈ V_D, IsBoxBdryPoint L x → x 0 = L / 2 ∨ x 1 = L / 2)
    (hN : ∀ x ∈ V_N, IsBoxBdryPoint L x → x 0 = L / 2 ∨ x 1 = L / 2) :
    ¬ DataDetermine L hL V_D V_N := by
  intro H
  obtain ⟨-, hne, hdata⟩ := adjacent_face_harmonic_witness hL
  have h0 : (0 : R3) ∈ closedBox L := fun k => by simpa using (by positivity : (0 : ℝ) ≤ L / 2)
  exact hne (H _ _ (continuous_γW L) continuous_const (γW_bnd L) one_bnd
    (hdata V_D V_N hDN hD hN) 0 h0)

/-- **Adjacent faces.** Exact data on the disjoint balls of radius `L/8` centred at the face
centres `(L/2, 0, 0)` and `(0, L/2, 0)` do not determine a continuous conductivity. -/
theorem adjacent_face_disjoint_not_unique (hL : 0 < L) :
    ¬ DataDetermine L hL (ball (qP L) (L / 8)) (ball (qN1 L) (L / 8)) :=
  not_dataDetermine_of_witness hL (disjoint_qP_qN1 hL)
    (fun _ hx hb => Or.inl (qP_face hL hx hb)) (fun _ hx hb => Or.inr (face1_of_mem_ball hL hx hb))

/-- **Every placement.** Two disjoint balls on one face, on two adjacent faces, or on two opposite
faces: exact data do not determine `γ`. Same and adjacent faces use the harmonic gauge (this file);
opposite faces use the affine-layer witness of `OppositeFaceAffineLayerGauge3D`, a smaller class. -/
theorem disjoint_patch_not_unique_any_placement (hL : 0 < L) :
    ¬ DataDetermine L hL (ball (pD L) (L / 8)) (ball (pN L) (L / 8)) ∧
      ¬ DataDetermine L hL (ball (qP L) (L / 8)) (ball (qN1 L) (L / 8)) ∧
      ¬ ∀ (γ₁ γ₂ : R3 → ℝ) (h₁ : AffineLayerClass L (-1) (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 γ₁)
        (h₂ : AffineLayerClass L (-1) (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 γ₂),
        LocalDtNClose hL (pow_pos hL 2) (continuous_isoMat3 h₁.contDiff.continuous)
          (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
          (isAnisoElliptic_isoMat3 h₂.bnd) (ball (qP L) (L / 8)) (ball (qM L) (L / 8)) 0 →
        ∀ x ∈ closedBox L, γ₁ x = γ₂ x := by
  have h4 : (0 : ℝ) < L / 4 := by positivity
  refine ⟨not_dataDetermine_of_witness hL (disjoint_balls hL) (fun x hx hb => Or.inl ?_)
    (fun x hx hb => Or.inl ?_), adjacent_face_disjoint_not_unique hL,
    opposite_face_disjoint_not_unique hL (-1) le_rfl⟩
  · exact face_of_mem_ball (by simp [pD]) (by simp [pD, abs_of_pos h4]) (by simp [pD]) hL hx hb
  · exact face_of_mem_ball (by simp [pN]) (by simp [pN, neg_div, abs_neg, abs_of_pos h4])
      (by simp [pN]) hL hx hb

end Witness

end MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D
