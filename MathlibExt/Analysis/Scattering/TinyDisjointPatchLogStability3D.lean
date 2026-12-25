/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D

/-!
# Logarithmic stability of 3D Calderón from two tiny disjoint patches (AH106a)

`PartialDataSingleFaceLoss3D` (AH89) restricts the Neumann output to a patch of one face of the
box `Q_L = (-L/2, L/2]³`, while the Dirichlet input is still any `g ∈ H¹(Q_L)`. Here both are
restricted: the input lives on a source patch `V_D`, the output on a receiver patch `V_N`, two
arbitrary open sets meeting the open face `{x₀ = L/2}`. They can be as small as one likes, off
centre, and disjoint.

## Result

`tiny_disjoint_patch_log_stability_3D`: for `C²` conductivities equal to `1` off
`X ⊆ B̄(0, R)`, `2R < L`, in the a priori class `AprioriClass`, there are `K, ε₀ > 0` depending
only on the patches, the box and the class, such that `ε < ε₀` and `LocalDtNClose … V_D V_N ε`
give

`‖γ₁ - γ₂‖_{L²(Q_L)} ≤ K (log (1/ε))^{-κ}`, `κ = 2α/(2α + 3)`.

This is **one** logarithm, stronger than the log-log rate asked for in the dispatch, which is
recorded as the corollary `tiny_disjoint_patch_loglog_stability_3D`. The reason is that both
passes lose only a Hölder power (the conductivities are known in a collar of `∂Q_L`), so the full
data distance is `D ε^σ` and the full-data log estimate is applied to it directly, without the
log-type loss `lossDist` of `PartialDataSingleFaceLogLog3D`.
`tiny_disjoint_disc_log_stability_3D` is the case of two disjoint discs, and
`tiny_disjoint_patch_uniqueness_3D` the limit `ε → 0`.

## Route

* **Off-centre patches** (`front_mass_le_off`, `frame_mass_le_off`). The front estimate of
  `PartialDataSingleFaceLoss3D` is centred at `(L/2, 0, 0)`. Here it is applied to a translate in
  the face directions, and one more straight chain of balls in the plane `x₀ = m` joins
  `(m, c₁, c₂)` to `(m, 0, 0)`. This costs the extra exponent `offT`.
* **Small patches.** The patch size of that file is a fixed multiple of `u = (L/2 - R)/8`. A
  smaller patch is obtained by enlarging the known radius `R` to `R' = L/2 - 8u`.
* **Two passes** (`abs_pairing_sub_le_twoPassLoss`). Pass 1 fixes a source patch test `g` and
  upgrades the output from the receiver patch to all `C²` functions, with loss `P ε^τ`. Since
  `⟨Λ g, h⟩ = ⟨Λ h, g⟩`, pass 2 fixes any `C²` function `h`, now as the input, with the source
  patch tests as outputs, and gives `P (P ε^τ)^τ`. The bound used in each pass, the energy bound
  of the lift of the fixed input, holds for every input, so the second pass needs no new a
  priori assumption. It does need `P ε^τ` itself small, which is part of the choice of `ε₀`.

## What is not claimed

* The conductivities are assumed known (`= 1`) outside `B̄(0, R)`. The case with no known collar is
  not treated. Both patches lie on the one face `{x₀ = L/2}`.
* The a priori class is needed; without it no such estimate holds.
* `K`, `ε₀` depend on the patches and are not computed. The exponent `σ = τ²` is extremely small.
* The rate is not new. Alessandrini and Kim (arXiv 1202.5485, Theorem 2.5) prove an `L^∞` estimate
  with one logarithm on Lipschitz domains in dimension `n ≥ 3`, for conductivities known near the
  boundary, with input and output on the same boundary portion. Here the domain is a box, the norm
  is `L²`, and the two portions may be disjoint.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D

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
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceWeylBall3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.SlabFacePairing3D

/-! ## Off-centre points and translation -/

/-- The point `(m, c₁, c₂)`. -/
def offPoint (m : ℝ) (c : ℝ × ℝ) : R3 := !₂[m, c.1, c.2]

theorem supNorm3_offPoint {m : ℝ} {c : ℝ × ℝ} (hm : 0 ≤ m) (h1 : |c.1| ≤ m) (h2 : |c.2| ≤ m) :
    supNorm3 (offPoint m c) = m := by
  simp [supNorm3, offPoint, abs_of_nonneg hm, h1, h2]

theorem laplacian_comp_add_right' (U : R3 → ℝ) (e x : R3) :
    Δ (fun y => U (y + e)) x = Δ U (x + e) := by
  have h : (fun y => U (y + e)) = fun y => U (e + y) := by ext y; rw [add_comm]
  rw [h, laplacian_comp_add_left, add_comm]

/-- Integrals over a ball at `(m, c₁, c₂)` are integrals of the translate over the ball at
`(m, 0, 0)`. -/
theorem setIntegral_closedBall_offPoint (F : R3 → ℝ) (m ρ : ℝ) (c : ℝ × ℝ) :
    ∫ x in closedBall (offPoint m c) ρ, F (x - offPoint 0 c) =
      ∫ x in closedBall (frontPoint m) ρ, F x := by
  have h := (measurePreserving_sub_right (volume : Measure R3)
    (offPoint 0 c)).setIntegral_preimage_emb
    (measurableEmbedding_subRight (offPoint 0 c)) F (closedBall (frontPoint m) ρ)
  rw [← h]
  congr 2
  ext x
  have : x - offPoint 0 c - frontPoint m = x - offPoint m c := by
    ext i; fin_cases i <;> simp [offPoint, frontPoint]
  rw [mem_preimage, mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm, this]

/-! ## One pass from an off-centre patch -/

/-- The exponent `θ_c^N` of the extra segment from `(m, c₁, c₂)` to `(m, 0, 0)`. -/
def offT (L R : ℝ) : ℝ := chainExponent ^ chainSteps L R

theorem offT_pos (L R : ℝ) : 0 < offT L R := pow_pos chainExponent_mem.1 _

/-- `∫_{frame} w² ≤ N² · offFrameRate`. -/
def offFrameRate (L R ε : ℝ) : ℝ :=
  frameConst L R *
    ((frontHolderConst L R * faceRate L R ε ^ (frontExp L R / 2)) ^ offT L R) ^ chainT L R

theorem offFrameRate_nonneg {L R ε : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (hε : 0 ≤ ε) :
    0 ≤ offFrameRate L R ε := by
  unfold offFrameRate frameConst
  exact mul_nonneg (by positivity) (Real.rpow_nonneg (Real.rpow_nonneg (mul_nonneg
    (frontHolderConst_nonneg L R) (Real.rpow_nonneg (mul_nonneg (faceRateConst_pos hL hRL).le
      (Real.rpow_nonneg hε _)) _)) _) _)

/-- The loss factor of one pass. -/
def offLam (L R c_min C_max ε : ℝ) : ℝ :=
  6 * psiSlope (frameA L R) (frameB L R) * (1 + L) * (1 + C_max / c_min) *
    (1 + Real.sqrt 3 * zetaSlope (frameA' L R) (frameA L R) (frameB L R) (frameB' L R)) *
      liftConst L c_min C_max * Real.sqrt (offFrameRate L R ε)

section OnePass

variable {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
  (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)) (hE₁ : IsAnisoElliptic c_min C_max A₁)
  (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)) (hE₂ : IsAnisoElliptic c_min C_max A₂)

/-- Change of variables between the slab representative `U` at `(m, c₁, c₂)` and its normalised
translate at `(m, 0, 0)`. -/
theorem setIntegral_offPoint_transfer {L N a m ρ : ℝ} (w : H1Box3 L) {U : R3 → ℝ} {c : ℝ × ℝ}
    (hN : 0 < N) (hbox : closedBall (offPoint m c) ρ ⊆ boxSetND b3 L)
    (ha : ∀ x ∈ closedBall (offPoint m c) ρ, a < x 0)
    (hae : ∀ᵐ x ∂(μBox3 L), a < x 0 → U x = (w.1 x : EuclideanSpace ℝ (Fin 4)) 0) :
    ∫ x in closedBall (offPoint m c) ρ, h1c w 0 x ^ 2 =
      N ^ 2 * ∫ x in closedBall (frontPoint m) ρ, (N⁻¹ • fun y => U (y + offPoint 0 c)) x ^ 2 := by
  rw [← setIntegral_closedBall_offPoint _ m ρ c, ← integral_const_mul]
  refine setIntegral_congr_ae measurableSet_closedBall ?_
  have h1 := ae_restrict_of_ae_restrict_of_subset hbox (show ∀ᵐ x ∂(volume.restrict
    (boxSetND b3 L)), a < x 0 → U x = (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 from hae)
  filter_upwards [(ae_restrict_iff' measurableSet_closedBall).1 h1] with x hx hxb
  have := hx hxb (ha x hxb)
  simp only [Pi.smul_apply, smul_eq_mul, h1c, sub_add_cancel]
  rw [← this]
  field_simp

include hA₁ hE₁ hA₂ hE₂ in
/-- Step D at one face point `z`: the patch data with radius `r = u ε^{1/4}` bound the normalised
normal derivative of the slab representative by `faceRate L R ε`. -/
theorem abs_normal_le_faceRate {R : ℝ} (hRL : 2 * R < L) (hc_le : c_min ≤ C_max)
    (hS : ∀ x, (A₁ x ≠ 1 ∨ A₂ x ≠ 1) → ‖x‖ ≤ R) (g : H1Box3 L) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {U : R3 → ℝ}
    (hS2 : ∀ (r η : ℝ) (y₀ : ℝ × ℝ), 0 < r → -L / 2 ≤ y₀.1 - r → y₀.1 + r ≤ L / 2 →
      -L / 2 ≤ y₀.2 - r → y₀.2 + r ≤ L / 2 →
      |h1AnisoBilin L (fun _ => 1) (weakAnisoDirichletLift hL hc_min hA₁ hE₁ g -
          weakAnisoDirichletLift hL hc_min hA₂ hE₂ g) (embH1 L hL (patchTest L (lossR₀ L R) y₀ r)
        ((contDiff_patchTest L (lossR₀ L R) y₀ r).of_le (by simp)))| ≤ η →
      |gradVec U (faceAt L y₀) 0| ≤ η + 2 * r * (frontK L R *
        ‖h1ValLp L (weakAnisoDirichletLift hL hc_min hA₁ hE₁ g -
          weakAnisoDirichletLift hL hc_min hA₂ hE₂ g)‖))
    {z : ℝ × ℝ} (hz1 : |z.1| + lossUnit L R ≤ L / 2) (hz2 : |z.2| + lossUnit L R ≤ L / 2)
    (hdata : ∀ r : ℝ, 0 < r → r ≤ lossUnit L R →
      |weakAnisoDtNPairing hL hc_min hA₁ hE₁ g (embH1 L hL (patchTest L (lossR₀ L R) z r)
            ((contDiff_patchTest L (lossR₀ L R) z r).of_le (by simp))) -
          weakAnisoDtNPairing hL hc_min hA₂ hE₂ g (embH1 L hL (patchTest L (lossR₀ L R) z r)
            ((contDiff_patchTest L (lossR₀ L R) z r).of_le (by simp)))| ≤
        ε * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) *
          patchTestConst L (lossR₀ L R) r) :
    |(liftConst L c_min C_max * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g))⁻¹ *
      fderiv ℝ U (faceAt L z) (EuclideanSpace.single 0 1)| ≤ faceRate L R ε := by
  have hu := lossUnit_pos hRL
  have hR₀ : lossR₀ L R < L / 2 := lossR₀_lt hRL
  have hRR₀ : R < lossR₀ L R := by unfold lossR₀; linarith
  have hrate0 : 0 ≤ faceRate L R ε :=
    (mul_pos (faceRateConst_pos hL hRL) (Real.rpow_pos_of_pos hε _)).le
  set Ng := Real.sqrt (h1ValNormSq L g + h1GradNormSq L g)
  have hlc : 1 ≤ liftConst L c_min C_max := liftConst_ge_one hL hc_min hc_le
  rcases (mul_nonneg (zero_le_one.trans hlc) (Real.sqrt_nonneg _) :
    0 ≤ liftConst L c_min C_max * Ng).eq_or_lt with h0 | hNpos
  · rw [← h0, inv_zero, zero_mul, abs_zero]; exact hrate0
  have ht0 : 0 < ε ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hε _
  have ht1 : ε ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε1 (by norm_num)
  have hP := patch_rate_le hL hRL hε hε1
  set r := lossUnit L R * ε ^ (1 / 4 : ℝ) with hr_def
  have hr : 0 < r := mul_pos hu ht0
  have hru : r ≤ lossUnit L R := by rw [hr_def]; nlinarith
  have hη := hdata r hr hru
  rw [weakAnisoDtNPairing_sub_eq_collar hL hc_min hA₁ hE₁ hA₂ hE₂ g
    ((contDiff_patchTest L (lossR₀ L R) z r).of_le (by simp))
    (fun y hy j => gradVec_eq_zero_of_halfspace (R₀ := (lossR₀ L R + L / 2) / 2) (by linarith)
      (fun x hx => patchTest_eq_zero hR₀ _ r hx) (hS y hy) j)] at hη
  obtain ⟨a1, a2⟩ := abs_le.1 (by linarith : |z.1| ≤ L / 2 - r)
  obtain ⟨b1, b2⟩ := abs_le.1 (by linarith : |z.2| ≤ L / 2 - r)
  have hb := hS2 r _ z hr (by linarith) (by linarith) (by linarith) (by linarith) hη
  exact (abs_inv_mul_le_rate (X := fderiv ℝ U (faceAt L z) (EuclideanSpace.single 0 1))
    (P := patchTestConst L (lossR₀ L R) r) rfl hNpos hlc
    (norm_h1ValLp_liftDiff_le hL hc_min hA₁ hE₁ hA₂ hE₂ hc_le g) (frontK_nonneg hL hRL) hr.le
    hε.le (by unfold patchTestConst; exact Real.sqrt_nonneg _) hb).trans hP

include hA₁ hE₁ hA₂ hE₂ in
/-- **Front start at an off-centre face point `c`.** As `front_mass_le` of
`PartialDataSingleFaceLoss3D`, but the patch tests are centred in the face square
`|y₁ - c₁|, |y₂ - c₂| ≤ r₃` around any `c` at distance `≥ 2u` from the edges of the face, and the
conclusion is on the ball `B̄((m, c₁, c₂), ρ)`. The proof applies `front_ball_holder` to the
translate `x ↦ U (x + (0, c₁, c₂))` of the slab representative. -/
theorem front_mass_le_off {c : ℝ × ℝ} {R : ℝ} (hR : 0 < R) (hRL : 2 * R < L) (hc_le : c_min ≤ C_max)
    (hc₁ : |c.1| + 2 * lossUnit L R ≤ L / 2) (hc₂ : |c.2| + 2 * lossUnit L R ≤ L / 2)
    (hS : ∀ x, (A₁ x ≠ 1 ∨ A₂ x ≠ 1) → ‖x‖ ≤ R) (g : H1Box3 L) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hsm : FaceRateSmall L R ε)
    (hdata : ∀ (y₀ : ℝ × ℝ) (r : ℝ), 0 < r → r ≤ lossUnit L R → |y₀.1 - c.1| ≤ frontR₃ L R →
      |y₀.2 - c.2| ≤ frontR₃ L R →
      |weakAnisoDtNPairing hL hc_min hA₁ hE₁ g (embH1 L hL (patchTest L (lossR₀ L R) y₀ r)
            ((contDiff_patchTest L (lossR₀ L R) y₀ r).of_le (by simp))) -
          weakAnisoDtNPairing hL hc_min hA₂ hE₂ g (embH1 L hL (patchTest L (lossR₀ L R) y₀ r)
            ((contDiff_patchTest L (lossR₀ L R) y₀ r).of_le (by simp)))| ≤
        ε * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) *
          patchTestConst L (lossR₀ L R) r) :
    ∫ y in closedBall (offPoint (frontM L R) c) (chainRad L R),
        h1c (weakAnisoDirichletLift hL hc_min hA₁ hE₁ g -
          weakAnisoDirichletLift hL hc_min hA₂ hE₂ g) 0 y ^ 2 ≤
      (liftConst L c_min C_max * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g)) ^ 2 *
        (frontHolderConst L R * faceRate L R ε ^ (frontExp L R / 2)) := by
  have hu := lossUnit_pos hRL
  set u := lossUnit L R with hu_def
  set R₀ := lossR₀ L R with hR₀_def
  have hR₀ : R₀ < L / 2 := lossR₀_lt hRL
  have hR₀lo : -L / 2 ≤ R₀ := by rw [hR₀_def]; unfold lossR₀; linarith
  have hRR₀ : R < R₀ := by rw [hR₀_def]; unfold lossR₀; linarith
  have hL8 : 8 * u ≤ L / 2 := by rw [hu_def]; unfold lossUnit; linarith
  set w := weakAnisoDirichletLift hL hc_min hA₁ hE₁ g - weakAnisoDirichletLift hL hc_min hA₂ hE₂ g
    with hw_def
  have hw := liftDiff_mem_H10 hL hc_min hA₁ hE₁ hA₂ hE₂ g
  have hharm1 : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      (∀ x : R3, x 0 ≤ R₀ → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 :=
    fun φ hφ hb h0 => h1AnisoBilin_liftDiff_eq_zero hL hc_min hA₁ hE₁ hA₂ hE₂ g hφ hb
      fun x hx j => gradVec_eq_zero_of_halfspace hRR₀ h0 (hS x hx) j
  obtain ⟨U, hU, hΔ, hae, hface, hbd, hS2⟩ := exists_slab_rep_face_bound hL hR₀lo hR₀ hw hharm1
  have hq : (L / 2 - R₀) / 4 = u := by rw [hR₀_def, half_sub_lossR₀]; ring
  rw [hq] at hΔ hae hbd
  set e : R3 := offPoint 0 c with he_def
  have he0 : ∀ x : R3, (x + e) 0 = x 0 := fun x => by simp [he_def, offPoint]
  set U₁ : R3 → ℝ := fun x => U (x + e) with hU₁_def
  have hU₁ : ContDiff ℝ ∞ U₁ := hU.comp (contDiff_id.add contDiff_const)
  set K := frontK L R with hK_def
  have hK : 0 ≤ K := frontK_nonneg hL hRL
  rw [show slabRepConst L (L / 2 - R₀) = K from rfl] at hS2 hbd
  set Ng := Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) with hNg_def
  set lc := liftConst L c_min C_max with hlc_def
  have hlc : 1 ≤ lc := liftConst_ge_one hL hc_min hc_le
  set N := lc * Ng with hN_def
  have hN0 : 0 ≤ N := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hwN : ‖h1ValLp L w‖ ≤ N := norm_h1ValLp_liftDiff_le hL hc_min hA₁ hE₁ hA₂ hE₂ hc_le g
  -- the front ball
  set ρc := chainRad L R with hρc_def
  have hρc : 0 < ρc := by rw [hρc_def]; unfold chainRad; linarith
  have hρu : 40 * ρc = u := by rw [hρc_def]; unfold chainRad; ring
  set m := frontM L R with hm_def
  have hm : m = L / 2 - 9 * ρc := frontM_eq L R
  have hm0 : 0 ≤ m := by rw [hm]; linarith
  have hballbox : closedBall (offPoint m c) ρc ⊆ boxSetND b3 L :=
    closedBall_subset_box (by
      rw [supNorm3_offPoint hm0 (by rw [hm]; linarith) (by rw [hm]; linarith), hm]; linarith)
  have hx0' : ∀ x ∈ closedBall (offPoint m c) ρc, |x 0 - m| ≤ ρc := fun x hx => by
    have := abs_coord_le_dist x (offPoint m c) 0
    simp only [offPoint] at this
    simpa using this.trans hx
  have hx0 : ∀ x ∈ closedBall (frontPoint m) ρc, |x 0 - m| ≤ ρc := fun x hx => by
    have := abs_coord_le_dist x (frontPoint m) 0
    simp only [frontPoint] at this
    simpa using this.trans hx
  by_cases hNz : N = 0
  · have h := (setIntegral_sq_le_of_subset_box w measurableSet_closedBall hballbox).trans
      (pow_le_pow_left₀ (norm_nonneg _) hwN 2)
    rw [hNz] at h ⊢
    simpa using h
  have hNpos : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hNz)
  set U' : R3 → ℝ := N⁻¹ • U₁ with hU'_def
  have hU' : ContDiff ℝ ∞ U' := hU₁.const_smul N⁻¹
  have hUd : Differentiable ℝ U₁ := hU₁.differentiable (by simp)
  set ε' := faceRate L R ε with hε'_def
  have hε'0 : 0 < ε' := mul_pos (faceRateConst_pos hL hRL) (Real.rpow_pos_of_pos hε _)
  obtain ⟨hε'1, hdr, hsmall⟩ := hsm
  have hΔ' : ∀ x : R3, L / 2 - u < x 0 → x 0 < L / 2 → Δ U' x = 0 := fun x h1 h2 => by
    rw [hU'_def, _root_.InnerProductSpace.laplacian_smul _ ((hU₁.of_le (by simp)).contDiffAt),
      hU₁_def, laplacian_comp_add_right',
      hΔ (x + e) (by rw [he0, abs_lt]; constructor <;> linarith),
      smul_zero]
  have hzero' : ∀ x : R3, x 0 = L / 2 → U' x = 0 := fun x hx => by
    simp [hU'_def, hU₁_def, hface (x + e) (by rw [he0]; exact hx)]
  have hr₃ : frontR₃ L R = 3 * u / 4 := by rw [hu_def]; rfl
  have hr₃u' : u = lossUnit L R := hu_def
  have hnormal' : ∀ x : R3, x 0 = L / 2 → |x 1| ≤ frontR₃ L R → |x 2| ≤ frontR₃ L R →
      |fderiv ℝ U' x (EuclideanSpace.single 0 1)| ≤ ε' := by
    intro x hx h1 h2
    set z : ℝ × ℝ := (x 1 + c.1, x 2 + c.2) with hz_def
    have hxe : x + e = faceAt L z := by
      ext i; fin_cases i <;> simp [faceAt, hx, he_def, offPoint, hz_def]
    rw [hU'_def, fderiv_const_smul (hUd x), hU₁_def, fderiv_comp_add_right, hxe]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact abs_normal_le_faceRate hL hc_min hA₁ hE₁ hA₂ hE₂ hRL hc_le hS g hε hε1 hS2
      (by rw [← hr₃u']; have : |z.1| ≤ |x 1| + |c.1| := abs_add_le _ _; linarith)
      (by rw [← hr₃u']; have : |z.2| ≤ |x 2| + |c.2| := abs_add_le _ _; linarith)
      fun r hr hru => hdata z r hr hru (by simpa [hz_def] using h1) (by simpa [hz_def] using h2)
  have hbd' : ∀ x : R3, L / 2 - frontR₃ L R ≤ x 0 → x 0 ≤ L / 2 → ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k U' x‖ ≤ K := by
    intro x h1 h2 k hk
    rw [hU'_def, iteratedFDeriv_const_smul_apply ((hU₁.of_le (by simp)).contDiffAt), norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hNpos, inv_mul_le_iff₀ hNpos, hU₁_def,
      iteratedFDeriv_comp_add_right]
    have hr₃u : frontR₃ L R ≤ u := by rw [hr₃]; linarith
    refine (hbd (x + e) (by rw [he0, abs_le]; constructor <;> linarith) k hk).trans ?_
    rw [mul_comm N K]
    exact mul_le_mul_of_nonneg_left hwN hK
  have hball' : ∀ x ∈ closedBall (frontPoint m) ρc, x 0 < L / 2 ∧
      dist ((slabChart L).symm x) (frontCentre (frontD L R)) ≤ frontRho L R := by
    intro x hx
    have h := hx0 x hx
    refine ⟨by rw [abs_le] at h; linarith, ?_⟩
    rw [← slabChart_symm_frontPoint L (frontD L R), (slabChart L).symm.dist_eq]
    refine (dist_triangle x (frontPoint m) _).trans ?_
    have hd : frontD L R = u / 8 := by rw [hu_def]; rfl
    have hρh : frontRho L R = 3 * u / 8 := by rw [hu_def]; rfl
    rw [dist_frontPoint, abs_of_nonpos (by rw [hd]; linarith [hm, hρu]), hρh, hd]
    have := mem_closedBall.1 hx
    linarith [hm, hρu]
  have hd0 : 0 < frontD L R := by unfold frontD; linarith
  have h23 : frontR₂ L R < frontR₃ L R := by unfold frontR₂ frontR₃; linarith
  have h3 : frontR₃ L R < u := by rw [hr₃]; linarith
  have hρ0 : 0 ≤ frontRho L R := by unfold frontRho; linarith
  have hρ2 : frontRho L R < frontR₂ L R := by unfold frontRho frontR₂; linarith
  have hF := front_ball_holder (L := L) hU' hΔ' hzero' hnormal' hbd' hd0 hdr h23 h3 hρ0 hρ2
    hε'0 hε'1 hK hsmall hball'
  -- transfer from `U'` to `w`
  have htr := setIntegral_offPoint_transfer w (U := U) (c := c) hNpos hballbox
    (fun x hx => by have h := hx0' x hx; rw [abs_le] at h; linarith) hae
  rw [htr]
  refine mul_le_mul_of_nonneg_left (hF.trans ?_) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε'0.le _)

/-- **`L²` smallness of `w` on the whole frame** `a' ≤ ‖x‖_∞ ≤ b'` from an off-centre patch: one
extra straight chain in the plane `x₀ = m` from `(m, c₁, c₂)` to `(m, 0, 0)`, then the frame chain
of `PartialDataSingleFaceLossAssembly3D`. -/
theorem frame_mass_le_off {c : ℝ × ℝ} {R : ℝ} (hR : 0 < R) (hRL : 2 * R < L) (hc_le : c_min ≤ C_max)
    (hc₁ : |c.1| + 2 * lossUnit L R ≤ L / 2) (hc₂ : |c.2| + 2 * lossUnit L R ≤ L / 2)
    (hS : ∀ x, (A₁ x ≠ 1 ∨ A₂ x ≠ 1) → ‖x‖ ≤ R) (g : H1Box3 L) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hsm : FaceRateSmall L R ε)
    (hdata : ∀ (y₀ : ℝ × ℝ) (r : ℝ), 0 < r → r ≤ lossUnit L R → |y₀.1 - c.1| ≤ frontR₃ L R →
      |y₀.2 - c.2| ≤ frontR₃ L R →
      |weakAnisoDtNPairing hL hc_min hA₁ hE₁ g (embH1 L hL (patchTest L (lossR₀ L R) y₀ r)
            ((contDiff_patchTest L (lossR₀ L R) y₀ r).of_le (by simp))) -
          weakAnisoDtNPairing hL hc_min hA₂ hE₂ g (embH1 L hL (patchTest L (lossR₀ L R) y₀ r)
            ((contDiff_patchTest L (lossR₀ L R) y₀ r).of_le (by simp)))| ≤
        ε * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) *
          patchTestConst L (lossR₀ L R) r) :
    ∫ x in frameSet (frameA' L R) (frameB' L R),
        h1c (weakAnisoDirichletLift hL hc_min hA₁ hE₁ g -
          weakAnisoDirichletLift hL hc_min hA₂ hE₂ g) 0 x ^ 2 ≤
      (liftConst L c_min C_max * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g)) ^ 2 *
        offFrameRate L R ε := by
  have hu := lossUnit_pos hRL
  set u := lossUnit L R with hu_def
  set ρ := chainRad L R with hρ_def
  have hρ : 0 < ρ := by rw [hρ_def]; unfold chainRad; linarith
  have hρu : u = 40 * ρ := by rw [hρ_def]; unfold chainRad; ring
  have ha' : frameA' L R = R + 10 * ρ := by unfold frameA'; rw [← hu_def, hρu]; ring
  have hb' : frameB' L R = L / 2 - 10 * ρ := by unfold frameB'; rw [← hu_def, hρu]; ring
  set w := weakAnisoDirichletLift hL hc_min hA₁ hE₁ g - weakAnisoDirichletLift hL hc_min hA₂ hE₂ g
    with hw_def
  set N := liftConst L c_min C_max * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) with hN_def
  have hlc := liftConst_ge_one hL hc_min hc_le
  have hN0 : 0 ≤ N := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hwN : ‖h1ValLp L w‖ ≤ N := norm_h1ValLp_liftDiff_le hL hc_min hA₁ hE₁ hA₂ hE₂ hc_le g
  set Q := frontHolderConst L R * faceRate L R ε ^ (frontExp L R / 2) with hQ_def
  have hQ : 0 ≤ Q := mul_nonneg (frontHolderConst_nonneg L R)
    (Real.rpow_nonneg (mul_pos (faceRateConst_pos hL hRL) (Real.rpow_pos_of_pos hε _)).le _)
  have h0 := front_mass_le_off hL hc_min hA₁ hE₁ hA₂ hE₂ hR hRL hc_le hc₁ hc₂ hS g hε hε1 hsm hdata
  rw [← hQ_def, ← hN_def] at h0
  have hfr : ∀ x ∈ frameSet (frameA' L R - ρ) (frameB' L R + ρ),
      R + 9 * ρ ≤ supNorm3 x ∧ supNorm3 x ≤ L / 2 - 9 * ρ := fun x hx => by
    obtain ⟨h1, h2⟩ := hx
    rw [ha'] at h1; rw [hb'] at h2
    constructor <;> linarith
  have hlen : 4 * (frameB' L R + ρ) ≤ (chainSteps L R : ℝ) * ρ := by
    unfold chainSteps
    have h := Nat.le_ceil (4 * (frameB' L R + ρ) / ρ)
    rw [div_le_iff₀ hρ] at h
    push_cast
    nlinarith
  have hLR : L / 2 = R + 320 * ρ := by
    have : u = (L / 2 - R) / 8 := rfl
    linarith
  have hrep : ∀ x ∈ frameSet (frameA' L R - ρ) (frameB' L R + ρ), ∃ U : R3 → ℝ,
      ContDiff ℝ ∞ U ∧ (∀ y ∈ ball x (4 * ρ), Δ U y = 0) ∧
        ∀ᵐ y ∂(volume.restrict (ball x (4 * ρ))), h1c w 0 y = U y :=
    (fun x hx => by
      obtain ⟨h1, h2⟩ := hfr x hx
      have hball : closedBall x (8 * ρ) ⊆ boxSetND b3 L := closedBall_subset_box (by linarith)
      have havoid : ∀ y ∈ ball x (8 * ρ), R < ‖y‖ := fun y hy => by
        have := (supNorm3_mem_ball hy).1
        have := supNorm3_le_norm y
        linarith
      obtain ⟨U, hU, hΔ, hae⟩ := exists_smooth_harmonic_rep_ball hL w (by positivity) hball
        (fun φ hφ hsupp => h1AnisoBilin_liftDiff_eq_zero hL hc_min hA₁ hE₁ hA₂ hE₂ g
          (contDiff_two_of_top hφ) (vanishesBoxBdryR_of_tsupport hL hball hsupp)
          fun y hy j => gradVec_eq_zero_of_tsupport hsupp havoid (hS y hy) j)
      have h84 : 8 * ρ / 2 = 4 * ρ := by ring
      rw [h84] at hΔ hae
      exact ⟨U, hU, hΔ, hae.mono fun _ h => h.symm⟩)
  have hbig : ∀ x ∈ frameSet (frameA' L R - ρ) (frameB' L R + ρ),
      ∫ y in closedBall x (3 * ρ), h1c w 0 y ^ 2 ≤ N ^ 2 :=
    (fun x hx => by
      obtain ⟨h1, h2⟩ := hfr x hx
      exact (setIntegral_sq_le_of_subset_box w measurableSet_closedBall
        (closedBall_subset_box (by linarith))).trans (pow_le_pow_left₀ (norm_nonneg _) hwN 2))
  have hNs : 0 < chainSteps L R := by unfold chainSteps; omega
  -- the extra segment `(m, c₁, c₂) → (m, 0, 0)`
  have hm : frontM L R = frameB' L R + ρ := rfl
  have hm0 : 0 ≤ frontM L R := by rw [hm, hb']; linarith
  have hcm₁ : |c.1| ≤ frontM L R := by rw [hm, hb']; linarith
  have hcm₂ : |c.2| ≤ frontM L R := by rw [hm, hb']; linarith
  have hsa : supNorm3 (offPoint (frontM L R) c) ≤ frontM L R :=
    (supNorm3_offPoint hm0 hcm₁ hcm₂).le
  have hsb : supNorm3 (frontPoint (frontM L R)) ≤ frontM L R := (supNorm3_frontPoint hm0).le
  have hseg : segment ℝ (offPoint (frontM L R) c) (frontPoint (frontM L R)) ⊆
      frameSet (frameA' L R - ρ) (frameB' L R + ρ) := by
    rw [← hm]
    refine segment_subset_frameSet_of_const hsa hsb 0 (by simp [offPoint, frontPoint]) ?_
    have : offPoint (frontM L R) c 0 = frontM L R := by simp [offPoint]
    rw [this, abs_of_nonneg hm0, hm, ha', hb']
    linarith
  have h1 := segment_chain hNs hρ (sq_nonneg N) (mul_nonneg (sq_nonneg N) hQ) hrep hbig hseg
    ((norm_sub_le_of_supNorm3 hsa hsb).trans (by rw [hm]; exact hlen)) h0
  rw [rpow_mul_rpow_one_sub (sq_nonneg N) hQ] at h1
  have hQ' : 0 ≤ Q ^ chainExponent ^ chainSteps L R := Real.rpow_nonneg hQ _
  have hmain := setIntegral_frameSet_sq_le_of_front (w := h1c w 0) (a' := frameA' L R)
    (b' := frameB' L R) (ρ := ρ) (M := N ^ 2) (δ₀ := N ^ 2 * Q ^ chainExponent ^ chainSteps L R)
    (N := chainSteps L R) hNs hρ (sq_nonneg _) (mul_nonneg (sq_nonneg _) hQ')
    (by rw [ha']; linarith) hlen hrep hbig h1
  refine hmain.trans (le_of_eq ?_)
  rw [rpow_mul_rpow_one_sub (sq_nonneg N) hQ']
  unfold offFrameRate chainT frameConst offT
  rw [← hQ_def]
  push_cast
  ring

include hA₁ hE₁ hA₂ hE₂ in
/-- **One pass: patch output to full output (anisotropic, identity outside `B̄(0, R)`).** For one
fixed input `g`, patch-test data around the face point `c` control the pairing against every
`C²` function. -/
theorem abs_pairing_sub_le_offLam {c : ℝ × ℝ} {R : ℝ} (hR : 0 < R) (hRL : 2 * R < L)
    (hc_le : c_min ≤ C_max) (hc₁ : |c.1| + 2 * lossUnit L R ≤ L / 2)
    (hc₂ : |c.2| + 2 * lossUnit L R ≤ L / 2)
    (hS : ∀ x, (A₁ x ≠ 1 ∨ A₂ x ≠ 1) → ‖x‖ ≤ R) (g : H1Box3 L)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hsm : FaceRateSmall L R ε)
    (hdata : ∀ (y₀ : ℝ × ℝ) (r : ℝ), 0 < r → r ≤ lossUnit L R → |y₀.1 - c.1| ≤ frontR₃ L R →
      |y₀.2 - c.2| ≤ frontR₃ L R →
      |weakAnisoDtNPairing hL hc_min hA₁ hE₁ g (embH1 L hL (patchTest L (lossR₀ L R) y₀ r)
            ((contDiff_patchTest L (lossR₀ L R) y₀ r).of_le (by simp))) -
          weakAnisoDtNPairing hL hc_min hA₂ hE₂ g (embH1 L hL (patchTest L (lossR₀ L R) y₀ r)
            ((contDiff_patchTest L (lossR₀ L R) y₀ r).of_le (by simp)))| ≤
        ε * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) *
          patchTestConst L (lossR₀ L R) r)
    {h : R3 → ℝ} (hh : ContDiff ℝ 2 h) :
    |weakAnisoDtNPairing hL hc_min hA₁ hE₁ g (embH1 L hL h (hh.of_le (by norm_num))) -
        weakAnisoDtNPairing hL hc_min hA₂ hE₂ g (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      offLam L R c_min C_max ε * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) *
        Real.sqrt (h1ValNormSq L (embH1 L hL h (hh.of_le (by norm_num))) +
          h1GradNormSq L (embH1 L hL h (hh.of_le (by norm_num)))) := by
  obtain ⟨hRa', ha, hab, hb, hb'L, ha0⟩ := frame_order hR hRL
  have hbL : frameB L R ≤ L / 2 := by linarith
  obtain ⟨hψ, hψb, hψA, hKψ, hζ, hζ1, hKζ, hζA, hψζ⟩ := shell_inputs (L := L) ha0 ha hab hb hbL
    (S := fun x => A₁ x ≠ 1 ∨ A₂ x ≠ 1)
    (fun x hx => (supNorm3_le_norm x).trans_lt ((hS x hx).trans_lt hRa'))
  have hsh := abs_weakAnisoDtNPairing_sub_le_shell hL hc_min hA₁ hE₁ hA₂ hE₂ hψ hψb hψA hKψ hζ
    hζ1 hKζ hζA hψζ g hh
  set w := weakAnisoDirichletLift hL hc_min hA₁ hE₁ g - weakAnisoDirichletLift hL hc_min hA₂ hE₂ g
    with hw_def
  set zS := zetaSlope (frameA' L R) (frameA L R) (frameB L R) (frameB' L R)
  set Kψ := psiSlope (frameA L R) (frameB L R)
  have hzS : 0 ≤ zS := zetaSlope_nonneg ha hb
  have hKψ0 : 0 ≤ Kψ := psiSlope_nonneg hab
  have hint : Integrable (fun x => h1c w 0 x ^ 2) (μBox3 L) :=
    integrable_sq_of_memLp (memLp_h1c L w 0)
  have hI1 := integral_sq_zetaCut_mul_le ha hb hint
  have hI2 := integral_sq_mul_grad_zetaCut_le ha hb hint
  rw [setIntegral_frameSet_muBox3 hb'L] at hI1 hI2
  have hF := frame_mass_le_off hL hc_min hA₁ hE₁ hA₂ hE₂ hR hRL hc_le hc₁ hc₂ hS g hε hε1 hsm hdata
  rw [← hw_def] at hF
  set F := ∫ x in frameSet (frameA' L R) (frameB' L R), h1c w 0 x ^ 2
  set Ng := Real.sqrt (h1ValNormSq L g + h1GradNormSq L g)
  set lc := liftConst L c_min C_max
  have hlc := liftConst_ge_one hL hc_min hc_le
  set N := lc * Ng with hN_def
  have hN0 : 0 ≤ N := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  set fr := offFrameRate L R ε
  have hfr : 0 ≤ fr := offFrameRate_nonneg hL hRL hε.le
  have hsF : Real.sqrt F ≤ N * Real.sqrt fr := by
    rw [← Real.sqrt_sq hN0, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hF
  have hs1 : Real.sqrt (∫ x, (zetaCut (frameA' L R) (frameA L R) (frameB L R) (frameB' L R) x *
      h1c w 0 x) ^ 2 ∂(μBox3 L)) ≤ N * Real.sqrt fr :=
    (Real.sqrt_le_sqrt hI1).trans hsF
  have hs2 : Real.sqrt (∫ x, h1c w 0 x ^ 2 * ∑ j : Fin 3, gradVec (zetaCut (frameA' L R)
      (frameA L R) (frameB L R) (frameB' L R)) x j ^ 2 ∂(μBox3 L)) ≤
      Real.sqrt 3 * zS * (N * Real.sqrt fr) := by
    refine (Real.sqrt_le_sqrt hI2).trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hzS]
    exact mul_le_mul_of_nonneg_left hsF (by positivity)
  set Nh := Real.sqrt (h1ValNormSq L (embH1 L hL h (hh.of_le (by norm_num))) +
          h1GradNormSq L (embH1 L hL h (hh.of_le (by norm_num))))
  have hNh : 0 ≤ Nh := Real.sqrt_nonneg _
  have hCc : 0 ≤ C_max / c_min := div_nonneg (by linarith) hc_min.le
  have hpre : 0 ≤ 6 * Kψ * (1 + L) * (1 + C_max / c_min) := by positivity
  refine hsh.trans ?_
  calc 6 * Kψ * (1 + L) * (1 + C_max / c_min) * (Real.sqrt (∫ x, (zetaCut (frameA' L R)
          (frameA L R) (frameB L R) (frameB' L R) x * h1c w 0 x) ^ 2 ∂(μBox3 L)) +
        Real.sqrt (∫ x, h1c w 0 x ^ 2 * ∑ j : Fin 3, gradVec (zetaCut (frameA' L R)
          (frameA L R) (frameB L R) (frameB' L R)) x j ^ 2 ∂(μBox3 L))) * Nh
      ≤ 6 * Kψ * (1 + L) * (1 + C_max / c_min) *
          (N * Real.sqrt fr + Real.sqrt 3 * zS * (N * Real.sqrt fr)) * Nh :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) hpre) hNh
    _ = offLam L R c_min C_max ε * Ng * Nh := by
        unfold offLam; rw [hN_def]; ring

end OnePass

/-! ## The Hölder form of one pass -/

/-- The Hölder exponent of one pass. -/
def passExp (L R : ℝ) : ℝ := lossExp L R * offT L R

/-- The Hölder constant of one pass (the `+ 1` only makes it positive). -/
def passConst (L R c_min C_max : ℝ) : ℝ :=
  6 * psiSlope (frameA L R) (frameB L R) * (1 + L) * (1 + C_max / c_min) *
    (1 + Real.sqrt 3 * zetaSlope (frameA' L R) (frameA L R) (frameB L R) (frameB' L R)) *
      liftConst L c_min C_max * Real.sqrt (offFrameRate L R 1) + 1

theorem passExp_pos {L R : ℝ} (hRL : 2 * R < L) : 0 < passExp L R :=
  mul_pos (lossExp_pos hRL) (offT_pos L R)

theorem offFrameRate_eq {L R ε : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (hε : 0 < ε) :
    offFrameRate L R ε = offFrameRate L R 1 * ε ^ (passExp L R * 2) := by
  have hc := (faceRateConst_pos hL hRL).le
  have hH := frontHolderConst_nonneg L R
  have h1 : faceRate L R ε = faceRate L R 1 * ε ^ (1 / 4 : ℝ) := by
    unfold faceRate; rw [Real.one_rpow, mul_one]
  have hf1 : 0 ≤ faceRate L R 1 := by unfold faceRate; rw [Real.one_rpow, mul_one]; exact hc
  unfold offFrameRate
  rw [h1, Real.mul_rpow hf1 (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le, ← mul_assoc,
    Real.mul_rpow (mul_nonneg hH (Real.rpow_nonneg hf1 _)) (Real.rpow_nonneg hε.le _),
    ← Real.rpow_mul hε.le,
    Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hH (Real.rpow_nonneg hf1 _)) _)
      (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le, ← mul_assoc]
  congr 2
  unfold passExp lossExp
  ring

theorem offLam_prefactor_nonneg {L R c_min C_max : ℝ} (hR : 0 < R) (hRL : 2 * R < L) (hL : 0 < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) :
    0 ≤ 6 * psiSlope (frameA L R) (frameB L R) * (1 + L) * (1 + C_max / c_min) *
      (1 + Real.sqrt 3 * zetaSlope (frameA' L R) (frameA L R) (frameB L R) (frameB' L R)) *
        liftConst L c_min C_max := by
  obtain ⟨-, ha, hab, hb, -, -⟩ := frame_order hR hRL
  have h1 := psiSlope_nonneg hab
  have h2 := zetaSlope_nonneg ha hb
  have h3 : 0 ≤ C_max / c_min := div_nonneg (by linarith) hc_min.le
  have h4 := liftConst_ge_one hL hc_min hc_le
  have : 0 ≤ liftConst L c_min C_max := by linarith
  positivity

theorem passConst_pos {L R c_min C_max : ℝ} (hR : 0 < R) (hRL : 2 * R < L) (hL : 0 < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) : 0 < passConst L R c_min C_max := by
  have := mul_nonneg (offLam_prefactor_nonneg hR hRL hL hc_min hc_le)
    (Real.sqrt_nonneg (offFrameRate L R 1))
  unfold passConst; linarith

theorem offLam_le {L R c_min C_max ε : ℝ} (hRL : 2 * R < L) (hL : 0 < L)
    (hε : 0 < ε) : offLam L R c_min C_max ε ≤ passConst L R c_min C_max * ε ^ passExp L R := by
  have h0 := offFrameRate_nonneg hL hRL (zero_le_one' ℝ)
  have e : Real.sqrt (ε ^ (passExp L R * 2)) = ε ^ passExp L R := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]; congr 1; ring
  unfold offLam passConst
  rw [offFrameRate_eq hL hRL hε, Real.sqrt_mul h0, e, ← mul_assoc]
  have := Real.rpow_nonneg hε.le (passExp L R)
  nlinarith

/-! ## Patch data and the two passes -/

/-- The `H¹(Q_L)` norm of a smooth function, as an element of `H1Box3 L`. -/
abbrev boxNorm (L : ℝ) (g : H1Box3 L) : ℝ := Real.sqrt (h1ValNormSq L g + h1GradNormSq L g)

/-- `g` vanishes at every point of the boundary of the closed box `[-L/2, L/2]³` outside `V`: a
boundary input living on the patch `V ∩ ∂Q_L`. -/
def VanishesOffPatch (L : ℝ) (V : Set R3) (g : R3 → ℝ) : Prop :=
  ∀ x : R3, (∀ i, |x i| ≤ L / 2) → (∃ i, |x i| = L / 2) → x ∉ V → g x = 0

theorem contDiff_one_of_top {g : R3 → ℝ} (h : ContDiff ℝ ∞ g) : ContDiff ℝ 1 g :=
  h.of_le (by simp)

/-- **Doubly local data.** The DtN pairings of `A₁`, `A₂` differ by at most `ε ‖g‖_{H¹} ‖h‖_{H¹}`
for smooth inputs `g` living on the source patch `V_D ∩ ∂Q_L` and smooth outputs `h` living on
the receiver patch `V_N ∩ ∂Q_L`. Nothing is said about any other pair. -/
def LocalDtNClose {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)) (hE₁ : IsAnisoElliptic c_min C_max A₁)
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (V_D V_N : Set R3) (ε : ℝ) : Prop :=
  ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h),
    VanishesOffPatch L V_D g → VanishesOffPatch L V_N h →
      |weakAnisoDtNPairing hL hc_min hA₁ hE₁ (embH1 L hL g (contDiff_one_of_top hg))
            (embH1 L hL h (contDiff_one_of_top hh)) -
          weakAnisoDtNPairing hL hc_min hA₂ hE₂ (embH1 L hL g (contDiff_one_of_top hg))
            (embH1 L hL h (contDiff_one_of_top hh))| ≤
        ε * boxNorm L (embH1 L hL g (contDiff_one_of_top hg)) *
          boxNorm L (embH1 L hL h (contDiff_one_of_top hh))

theorem bumpTest_eq_zero {r y t : ℝ} (hr : 0 < r) (ht : r ≤ |t - y|) : bumpTest r y t = 0 := by
  have h : unitBump (r⁻¹ * (t - y)) = 0 := by
    by_contra hne
    have hm : r⁻¹ * (t - y) ∈ Function.support (unitBumpData.normed volume) := hne
    rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul,
      abs_inv, abs_of_pos hr] at hm
    have h1 : r⁻¹ * |t - y| < 1 := hm
    rw [inv_mul_lt_iff₀ hr] at h1
    linarith
  unfold bumpTest; rw [h, mul_zero]

/-- The patch tests around `c` live on the patch `B((L/2, c₁, c₂), 4u) ∩ ∂Q_L`. -/
theorem vanishesOffPatch_patchTest {L R : ℝ} (hR : 0 < R) (hRL : 2 * R < L) {c : ℝ × ℝ}
    (hc₁ : |c.1| + 2 * lossUnit L R ≤ L / 2) (hc₂ : |c.2| + 2 * lossUnit L R ≤ L / 2)
    {V : Set R3} (hV : ball (faceAt L c) (4 * lossUnit L R) ⊆ V) {y₀ : ℝ × ℝ} {r : ℝ}
    (hr : 0 < r) (hru : r ≤ lossUnit L R) (h1 : |y₀.1 - c.1| ≤ frontR₃ L R)
    (h2 : |y₀.2 - c.2| ≤ frontR₃ L R) :
    VanishesOffPatch L V (patchTest L (lossR₀ L R) y₀ r) := by
  have hu := lossUnit_pos hRL
  unfold frontR₃ at h1 h2
  rintro x hx ⟨i, hi⟩ hxV
  by_contra hne
  have h0 : (lossR₀ L R + L / 2) / 2 < x 0 := by
    by_contra h
    exact hne (patchTest_eq_zero (lossR₀_lt hRL) y₀ r (not_lt.1 h))
  have hx0pos : 0 < x 0 := lt_trans (by unfold lossR₀; linarith) h0
  have hb1 : |x 1 - y₀.1| < r := by
    by_contra h
    exact hne (by unfold patchTest; rw [bumpTest_eq_zero hr (not_lt.1 h)]; ring)
  have hb2 : |x 2 - y₀.2| < r := by
    by_contra h
    exact hne (by unfold patchTest; rw [bumpTest_eq_zero (y := y₀.2) hr (not_lt.1 h)]; ring)
  have hd1 : |x 1 - c.1| < 2 * lossUnit L R := by
    have := abs_sub_le (x 1) y₀.1 c.1; linarith
  have hd2 : |x 2 - c.2| < 2 * lossUnit L R := by
    have := abs_sub_le (x 2) y₀.2 c.2; linarith
  have hx1 : |x 1| < L / 2 := by
    have := abs_sub_abs_le_abs_sub (x 1) c.1; linarith
  have hx2 : |x 2| < L / 2 := by
    have := abs_sub_abs_le_abs_sub (x 2) c.2; linarith
  have hx0 : x 0 = L / 2 := by
    fin_cases i
    · simpa [abs_of_pos hx0pos] using hi
    · exact absurd hi hx1.ne
    · exact absurd hi hx2.ne
  refine hxV (hV ?_)
  rw [mem_ball, dist_eq_norm]
  refine (norm_le_two_supNorm3 _).trans_lt ?_
  have : supNorm3 (x - faceAt L c) < 2 * lossUnit L R := by
    unfold supNorm3
    refine max_lt ?_ (max_lt ?_ ?_)
    · simp [faceAt, hx0, hu]
    · simpa [faceAt] using hd1
    · simpa [faceAt] using hd2
  linarith

/-- The final loss after two passes: `ε ↦ P (P ε^τ)^τ`. -/
def twoPassLoss (L R c_min C_max ε : ℝ) : ℝ :=
  passConst L R c_min C_max * (passConst L R c_min C_max * ε ^ passExp L R) ^ passExp L R

section TwoPass

variable {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
  (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)) (hE₁ : IsAnisoElliptic c_min C_max A₁)
  (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)) (hE₂ : IsAnisoElliptic c_min C_max A₂)

include hA₁ hE₁ hA₂ hE₂ in
/-- **Two passes.** Data on a source patch around `c_D` and a receiver patch around `c_N` of the
face `{x₀ = L/2}` control the DtN pairing difference for all `C²` inputs and outputs, with a
Hölder loss. First pass: `g` a source patch test, the output is upgraded from the receiver patch
to all of `∂Q_L`. Second pass: by symmetry of the pairing the roles are exchanged, and the
output of the first pass (any `C²` function `g`) becomes the fixed input, tested on the source
patch. The a priori bound needed in the second pass is the energy bound of the lift of `g`, which
holds for every `g`; no new assumption enters. -/
theorem abs_pairing_sub_le_twoPassLoss {R : ℝ} (hR : 0 < R) (hRL : 2 * R < L)
    (hc_le : c_min ≤ C_max) (hS : ∀ x, (A₁ x ≠ 1 ∨ A₂ x ≠ 1) → ‖x‖ ≤ R) {c_D c_N : ℝ × ℝ}
    (hD₁ : |c_D.1| + 2 * lossUnit L R ≤ L / 2) (hD₂ : |c_D.2| + 2 * lossUnit L R ≤ L / 2)
    (hN₁ : |c_N.1| + 2 * lossUnit L R ≤ L / 2) (hN₂ : |c_N.2| + 2 * lossUnit L R ≤ L / 2)
    {V_D V_N : Set R3} (hVD : ball (faceAt L c_D) (4 * lossUnit L R) ⊆ V_D)
    (hVN : ball (faceAt L c_N) (4 * lossUnit L R) ⊆ V_N)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hsm : FaceRateSmall L R ε)
    (hε2 : passConst L R c_min C_max * ε ^ passExp L R ≤ 1)
    (hsm2 : FaceRateSmall L R (passConst L R c_min C_max * ε ^ passExp L R))
    (hdata : LocalDtNClose hL hc_min hA₁ hE₁ hA₂ hE₂ V_D V_N ε)
    {g h : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) :
    |weakAnisoDtNPairing hL hc_min hA₁ hE₁ (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakAnisoDtNPairing hL hc_min hA₂ hE₂ (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      twoPassLoss L R c_min C_max ε * boxNorm L (embH1 L hL g (hg.of_le (by norm_num))) *
        boxNorm L (embH1 L hL h (hh.of_le (by norm_num))) := by
  have hR₀ := lossR₀_lt hRL
  have hP := passConst_pos hR hRL hL hc_min hc_le
  set ε₂ := passConst L R c_min C_max * ε ^ passExp L R with hε₂_def
  have hε₂ : 0 < ε₂ := mul_pos hP (Real.rpow_pos_of_pos hε _)
  -- first pass: a source patch test against every `C²` output
  have hpass1 : ∀ (y : ℝ × ℝ) (s : ℝ), 0 < s → s ≤ lossUnit L R → |y.1 - c_D.1| ≤ frontR₃ L R →
      |y.2 - c_D.2| ≤ frontR₃ L R → ∀ {f : R3 → ℝ} (hf : ContDiff ℝ 2 f),
      |weakAnisoDtNPairing hL hc_min hA₁ hE₁ (embH1 L hL (patchTest L (lossR₀ L R) y s)
            ((contDiff_patchTest L (lossR₀ L R) y s).of_le (by simp)))
            (embH1 L hL f (hf.of_le (by norm_num))) -
          weakAnisoDtNPairing hL hc_min hA₂ hE₂ (embH1 L hL (patchTest L (lossR₀ L R) y s)
            ((contDiff_patchTest L (lossR₀ L R) y s).of_le (by simp)))
            (embH1 L hL f (hf.of_le (by norm_num)))| ≤
        ε₂ * boxNorm L (embH1 L hL (patchTest L (lossR₀ L R) y s)
            ((contDiff_patchTest L (lossR₀ L R) y s).of_le (by simp))) *
          boxNorm L (embH1 L hL f (hf.of_le (by norm_num))) := by
    intro y s hs hsu hy1 hy2 f hf
    refine (abs_pairing_sub_le_offLam hL hc_min hA₁ hE₁ hA₂ hE₂ hR hRL hc_le hN₁ hN₂ hS _ hε hε1
      hsm (fun y₀ r hr hru h1 h2 => ?_) hf).trans ?_
    · refine (hdata _ _ (contDiff_patchTest L (lossR₀ L R) y s)
        (contDiff_patchTest L (lossR₀ L R) y₀ r)
        (vanishesOffPatch_patchTest hR hRL hD₁ hD₂ hVD hs hsu hy1 hy2)
        (vanishesOffPatch_patchTest hR hRL hN₁ hN₂ hVN hr hru h1 h2)).trans ?_
      exact mul_le_mul_of_nonneg_left (norm_patchTest_le hL hR₀ y₀ hr)
        (mul_nonneg hε.le (Real.sqrt_nonneg _))
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (offLam_le hRL hL hε) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  -- second pass, with `h` as the fixed input
  have hsymm : ∀ a b : H1Box3 L,
      weakAnisoDtNPairing hL hc_min hA₁ hE₁ a b - weakAnisoDtNPairing hL hc_min hA₂ hE₂ a b =
        weakAnisoDtNPairing hL hc_min hA₁ hE₁ b a - weakAnisoDtNPairing hL hc_min hA₂ hE₂ b a :=
    fun a b => by
      rw [weakAnisoDtNPairing_symm hL hc_min hA₁ hE₁ a b,
        weakAnisoDtNPairing_symm hL hc_min hA₂ hE₂ a b]
  rw [hsymm]
  refine (abs_pairing_sub_le_offLam hL hc_min hA₁ hE₁ hA₂ hE₂ hR hRL hc_le hD₁ hD₂ hS _ hε₂ hε2
    hsm2 (fun y₀ r hr hru h1 h2 => ?_) hg).trans ?_
  · rw [hsymm]
    refine (hpass1 y₀ r hr hru h1 h2 hh).trans ?_
    have := mul_le_mul_of_nonneg_left (norm_patchTest_le hL hR₀ y₀ hr)
      (mul_nonneg hε₂.le (Real.sqrt_nonneg (h1ValNormSq L (embH1 L hL h (hh.of_le (by norm_num))) +
        h1GradNormSq L (embH1 L hL h (hh.of_le (by norm_num))))))
    unfold boxNorm
    linarith
  · have hlam := offLam_le (c_min := c_min) (C_max := C_max) hRL hL hε₂
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlam
      (Real.sqrt_nonneg (h1ValNormSq L (embH1 L hL h (hh.of_le (by norm_num))) +
        h1GradNormSq L (embH1 L hL h (hh.of_le (by norm_num))))))
      (Real.sqrt_nonneg (h1ValNormSq L (embH1 L hL g (hg.of_le (by norm_num))) +
        h1GradNormSq L (embH1 L hL g (hg.of_le (by norm_num)))))
    unfold twoPassLoss boxNorm
    rw [← hε₂_def]
    linarith

end TwoPass

/-! ## Complex traces -/

/-- **Complexification of a real loss bound.** As
`norm_weakIsoDtNPairingC_sub_le_of_real`, but only real `C²` inputs `g` are needed. If for every
real `C²` functions `g`, `h` the real pairing difference is at most `λ ‖g‖_{H¹} ‖h‖_{H¹}`, then for
complex `C²`
traces the complex pairing difference is at most `4 λ ‖g₁‖_{H¹} ‖g₂‖_{H¹}`. -/
theorem norm_weakIsoDtNPairingC_sub_le_of_real_C2 {L c_min C_max lam : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hlam : 0 ≤ lam)
    (hreal : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      |weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hbnd₁)
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num))) -
        weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hbnd₂)
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        lam * boxNorm L (embH1 L hL g (hg.of_le (by norm_num))) *
          boxNorm L (embH1 L hL h (hh.of_le (by norm_num))))
    {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) :
    ‖weakIsoDtNPairingC hL hc_min hγ₁ hbnd₁ (embH1C L hL g₁ (hg₁.of_le (by norm_num)))
          (embH1C L hL g₂ (hg₂.of_le (by norm_num))) -
        weakIsoDtNPairingC hL hc_min hγ₂ hbnd₂ (embH1C L hL g₁ (hg₁.of_le (by norm_num)))
          (embH1C L hL g₂ (hg₂.of_le (by norm_num)))‖ ≤
      4 * lam * Real.sqrt (h1NormSqC L (embH1C L hL g₁ (hg₁.of_le (by norm_num)))) *
        Real.sqrt (h1NormSqC L (embH1C L hL g₂ (hg₂.of_le (by norm_num)))) := by
  set G₁ := embH1C L hL g₁ (hg₁.of_le (by norm_num))
  set G₂ := embH1C L hL g₂ (hg₂.of_le (by norm_num))
  have hr : ContDiff ℝ 2 (fun x => (g₂ x).re) := Complex.reCLM.contDiff.comp hg₂
  have hi : ContDiff ℝ 2 (fun x => (g₂ x).im) := Complex.imCLM.contDiff.comp hg₂
  have kr : ContDiff ℝ 2 (fun x => (g₁ x).re) := Complex.reCLM.contDiff.comp hg₁
  have ki : ContDiff ℝ 2 (fun x => (g₁ x).im) := Complex.imCLM.contDiff.comp hg₁
  have hG₁1 : G₁.1 = embH1 L hL (fun x => (g₁ x).re) (kr.of_le (by norm_num)) := rfl
  have hG₁2 : G₁.2 = embH1 L hL (fun x => (g₁ x).im) (ki.of_le (by norm_num)) := rfl
  have hG₂1 : G₂.1 = embH1 L hL (fun x => (g₂ x).re) (hr.of_le (by norm_num)) := rfl
  have hG₂2 : G₂.2 = embH1 L hL (fun x => (g₂ x).im) (hi.of_le (by norm_num)) := rfl
  set P₁ := weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hbnd₁)
  set P₂ := weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hbnd₂)
  have hC : ∀ (γ : R3 → ℝ) (hγ : Continuous γ) (hb : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max),
      weakIsoDtNPairingC hL hc_min hγ hb G₁ G₂ =
        (((weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
            G₁.1 G₂.1 - weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ)
              (isAnisoElliptic_isoMat3 hb) G₁.2 G₂.2 : ℝ) : ℂ) +
          Complex.I * ((weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ)
            (isAnisoElliptic_isoMat3 hb) G₁.1 G₂.2 + weakAnisoDtNPairing hL hc_min
              (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) G₁.2 G₂.1 : ℝ) : ℂ)) :=
    fun _ _ _ => rfl
  rw [hC γ₁ hγ₁ hbnd₁, hC γ₂ hγ₂ hbnd₂]
  refine (norm_complex_combo_sub_le _ _ _ _ _ _ _ _).trans ?_
  set N := fun u : H1Box3 L => Real.sqrt (h1ValNormSq L u + h1GradNormSq L u)
  have hN₁1 : N G₁.1 ≤ Real.sqrt (h1NormSqC L G₁) := Real.sqrt_le_sqrt (by
    unfold h1NormSqC; unfold h1ValNormSq h1GradNormSq; nlinarith [sq_nonneg ‖h1ValLp L G₁.2‖,
      sq_nonneg ‖h1GradLp L G₁.2‖])
  have hN₁2 : N G₁.2 ≤ Real.sqrt (h1NormSqC L G₁) := Real.sqrt_le_sqrt (by
    unfold h1NormSqC; unfold h1ValNormSq h1GradNormSq; nlinarith [sq_nonneg ‖h1ValLp L G₁.1‖,
      sq_nonneg ‖h1GradLp L G₁.1‖])
  have hN₂1 : N G₂.1 ≤ Real.sqrt (h1NormSqC L G₂) := Real.sqrt_le_sqrt (by
    unfold h1NormSqC; unfold h1ValNormSq h1GradNormSq; nlinarith [sq_nonneg ‖h1ValLp L G₂.2‖,
      sq_nonneg ‖h1GradLp L G₂.2‖])
  have hN₂2 : N G₂.2 ≤ Real.sqrt (h1NormSqC L G₂) := Real.sqrt_le_sqrt (by
    unfold h1NormSqC; unfold h1ValNormSq h1GradNormSq; nlinarith [sq_nonneg ‖h1ValLp L G₂.1‖,
      sq_nonneg ‖h1GradLp L G₂.1‖])
  have e : ∀ (u : H1Box3 L) (v : H1Box3 L), N u ≤ Real.sqrt (h1NormSqC L G₁) →
      N v ≤ Real.sqrt (h1NormSqC L G₂) →
      lam * N u * N v ≤ lam * Real.sqrt (h1NormSqC L G₁) * Real.sqrt (h1NormSqC L G₂) :=
    fun u v hu hv => by
      have h0u : 0 ≤ N u := Real.sqrt_nonneg _
      have h0v : 0 ≤ N v := Real.sqrt_nonneg _
      calc lam * N u * N v ≤ lam * Real.sqrt (h1NormSqC L G₁) * N v := by gcongr
        _ ≤ _ := by gcongr
  have t1 := (hreal _ _ kr hr).trans (e _ _ (hG₁1 ▸ hN₁1) (hG₂1 ▸ hN₂1))
  have t2 := (hreal _ _ ki hi).trans (e _ _ (hG₁2 ▸ hN₁2) (hG₂2 ▸ hN₂2))
  have t3 := (hreal _ _ kr hi).trans (e _ _ (hG₁1 ▸ hN₁1) (hG₂2 ▸ hN₂2))
  have t4 := (hreal _ _ ki hr).trans (e _ _ (hG₁2 ▸ hN₁2) (hG₂1 ▸ hN₂1))
  rw [hG₁1, hG₁2, hG₂1, hG₂2]
  linarith

/-! ## Smallness for small `ε` -/

theorem tendsto_rpow_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ => ε ^ a) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
  rw [Real.zero_rpow ha.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem eventually_faceRateSmall {L R : ℝ} (hRL : 2 * R < L) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), FaceRateSmall L R ε := by
  have hu := lossUnit_pos hRL
  have h1 : Tendsto (faceRate L R) (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_rpow_zero (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (faceRateConst L R)
    rwa [mul_zero] at this
  have h2 : Tendsto (fun ε => Real.sqrt (faceRate L R ε)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    rwa [Real.sqrt_zero] at this
  have h3 := h2.const_mul
    (capConst 2 (frontD L R) (frontK₁ L R) (frontVol L R (frontR₂ L R)) + 1)
  rw [mul_zero] at h3
  have hd : frontD L R < frontR₂ L R := by unfold frontD frontR₂; linarith
  filter_upwards [h1.eventually (gt_mem_nhds one_pos),
    h2.eventually (gt_mem_nhds (sub_pos.2 hd)), h3.eventually (gt_mem_nhds one_pos)]
    with ε e1 e2 e3
  exact ⟨e1.le, by linarith, e3.le⟩

/-- `4 P (P ε^τ)^τ = 4 P^{1+τ} ε^{τ²}`. -/
theorem four_twoPassLoss_eq {L R c_min C_max ε : ℝ} (hP : 0 < passConst L R c_min C_max)
    (hε : 0 < ε) :
    4 * twoPassLoss L R c_min C_max ε =
      4 * (passConst L R c_min C_max * passConst L R c_min C_max ^ passExp L R) *
        ε ^ (passExp L R * passExp L R) := by
  unfold twoPassLoss
  rw [Real.mul_rpow hP.le (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le]
  ring

theorem tendsto_log_inv : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop := by
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

/-- For small `ε`, `log (1 / (D ε^σ)) ≥ (σ/2) log (1/ε)`. -/
theorem eventually_log_inv_ge {D σ : ℝ} (hD : 0 < D) (hσ : 0 < σ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), σ / 2 * Real.log (1 / ε) ≤ Real.log (1 / (D * ε ^ σ)) := by
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_log_inv.const_mul_atTop (half_pos hσ)).eventually_ge_atTop (Real.log D)] with ε hε h
  have hε : 0 < ε := hε
  have e : Real.log (1 / (D * ε ^ σ)) = -(Real.log D + σ * Real.log ε) := by
    rw [one_div, Real.log_inv, Real.log_mul hD.ne' (Real.rpow_pos_of_pos hε _).ne',
      Real.log_rpow hε]
  rw [one_div, Real.log_inv] at h
  rw [e, one_div, Real.log_inv]
  linarith

/-! ## The stability theorem -/

open scoped FourierTransform

/-- **The a priori class** of the full-data theorem `calderon_end_to_end_log_stability_3D_H1`:
`C²` conductivities, equal to `1` off `X`, with values in `[c_min, C_max]`, gradient bound `M₁`
on the box, bound `M` on the Liouville potential `q = Δ√γ/√γ`, and an `H^α` bound `S_H` on `q`. -/
structure AprioriClass (X : Set R3) (L c_min C_max M₁ M α S_H : ℝ) (γ : R3 → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 γ
  supp : tsupport (fun x => γ x - 1) ⊆ X
  bnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max
  grad : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ x (b3 j)| ≤ M₁
  pot : ∀ x, ‖liouvillePotentialReal γ x‖ ≤ M
  sob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ) ζ‖ ^ 2) volume
  sob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ) ζ‖ ^ 2 ≤ S_H ^ 2

/-- An open set around a point of the open face `{x₀ = L/2}` contains a patch of the geometry of
`PartialDataSingleFaceLoss3D` for every small unit `u`. -/
theorem exists_patch_unit {L : ℝ} {V : Set R3} (hV : IsOpen V) {p : R3} (hp : p ∈ V)
    (hp0 : p 0 = L / 2) (hp1 : |p 1| < L / 2) (hp2 : |p 2| < L / 2) :
    ∃ s > 0, ∀ u, 0 < u → u ≤ s → ball (faceAt L (p 1, p 2)) (4 * u) ⊆ V ∧
      |p 1| + 2 * u ≤ L / 2 ∧ |p 2| + 2 * u ≤ L / 2 := by
  obtain ⟨t, ht, hball⟩ := Metric.isOpen_iff.1 hV p hp
  have hpe : faceAt L (p 1, p 2) = p := by
    ext i; fin_cases i <;> simp [faceAt, hp0]
  refine ⟨min (t / 4) (min ((L / 2 - |p 1|) / 2) ((L / 2 - |p 2|) / 2)),
    lt_min (by linarith) (lt_min (by linarith) (by linarith)), fun u _ hus => ?_⟩
  have h1 := hus.trans (min_le_left _ _)
  have h2 := hus.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 := hus.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [hpe]
  exact ⟨(ball_subset_ball (by linarith)).trans hball, by linarith, by linarith⟩

/-- **Logarithmic stability of 3D Calderón from two arbitrarily small patches of one face
(AH106a).** Let `V_D`, `V_N` be any open sets, each containing a point of the open face
`{x₀ = L/2, |x₁|, |x₂| < L/2}` of the box; they may be as small as one likes and disjoint. There
are `K` and `ε₀ > 0`, depending only on the patches, the box and the a priori class, such that
for any two conductivities of the class and any `ε < ε₀`: if the DtN pairings differ by at most
`ε ‖g‖ ‖h‖` for inputs `g` living on `V_D` and outputs `h` living on `V_N`, then
`‖γ₁ - γ₂‖_{L²(Q_L)} ≤ K (log (1/ε))^{-κ}`, `κ = 2α/(2α+3)`.

This is a single logarithm. The conductivities are known (`= 1`) outside `B̄(0, R)`, `2R < L`. -/
theorem tiny_disjoint_patch_log_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) (hM₁ : 0 ≤ M₁)
    (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) {V_D V_N : Set R3} (hVD : IsOpen V_D)
    (hVN : IsOpen V_N) (hD : ∃ p ∈ V_D, p 0 = L / 2 ∧ |p 1| < L / 2 ∧ |p 2| < L / 2)
    (hN : ∃ p ∈ V_N, p 0 = L / 2 ∧ |p 1| < L / 2 ∧ |p 2| < L / 2) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ (γ₁ γ₂ : R3 → ℝ)
      (h₁ : AprioriClass X L c_min C_max M₁ M α S_H γ₁)
      (h₂ : AprioriClass X L c_min C_max M₁ M α S_H γ₂) (ε : ℝ), 0 < ε → ε < ε₀ →
      LocalDtNClose hL hc_min (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N ε →
      Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤
        K * Real.log (1 / ε) ^ (-(2 * α / (2 * α + 3))) := by
  obtain ⟨p, hpV, hp0, hp1, hp2⟩ := hD
  obtain ⟨q, hqV, hq0, hq1, hq2⟩ := hN
  obtain ⟨s₁, hs₁, H₁⟩ := exists_patch_unit hVD hpV hp0 hp1 hp2
  obtain ⟨s₂, hs₂, H₂⟩ := exists_patch_unit hVN hqV hq0 hq1 hq2
  -- shrink the unit by enlarging the known ball radius `R` to `R' = L/2 - 8u`
  set u := min ((L / 2 - R) / 8) (min s₁ s₂) with hu_def
  have hu : 0 < u := lt_min (by linarith) (lt_min hs₁ hs₂)
  have huR : u ≤ (L / 2 - R) / 8 := min_le_left _ _
  have hu1 : u ≤ s₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hu2 : u ≤ s₂ := (min_le_right _ _).trans (min_le_right _ _)
  set R' := L / 2 - 8 * u with hR'_def
  have hRR' : R ≤ R' := by linarith
  have hR' : 0 < R' := by linarith
  have hR'L : 2 * R' < L := by linarith
  have hunit : lossUnit L R' = u := by unfold lossUnit; rw [hR'_def]; ring
  obtain ⟨hB₁, hp1', hp2'⟩ := H₁ u hu hu1
  obtain ⟨hB₂, hq1', hq2'⟩ := H₂ u hu hu2
  have hXsub' : X ⊆ closedBall (0 : R3) R' := hXsub.trans (closedBall_subset_closedBall hRR')
  have hP := passConst_pos (c_min := c_min) (C_max := C_max) hR' hR'L hL hc_min hc_le
  have hτ := passExp_pos hR'L
  set P := passConst L R' c_min C_max with hP_def
  set τ := passExp L R' with hτ_def
  set D := 4 * (P * P ^ τ) with hD_def
  have hDpos : 0 < D := by have := Real.rpow_pos_of_pos hP τ; positivity
  set σ := τ * τ with hσ_def
  have hσ : 0 < σ := mul_pos hτ hτ
  set κ := 2 * α / (2 * α + 3) with hκ_def
  have hκ : 0 < κ := by positivity
  set E := endToEndCalderonLogConst3D L c_min C_max M₁ M S_H with hE_def
  have hE : 0 ≤ E := by rw [hE_def]; unfold endToEndCalderonLogConst3D; positivity
  -- smallness of `ε`
  have t1 : Tendsto (fun ε : ℝ => P * ε ^ τ) (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_rpow_zero hτ).const_mul P
    rwa [mul_zero] at this
  have t1' : Tendsto (fun ε : ℝ => P * ε ^ τ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨t1, by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hP (Real.rpow_pos_of_pos hε _)⟩
  have t2 : Tendsto (fun ε : ℝ => 1 / (D * ε ^ σ)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := (tendsto_rpow_zero hσ).const_mul D
      rwa [mul_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hDpos (Real.rpow_pos_of_pos hε _)
  have hev := (eventually_faceRateSmall hR'L).and
    ((t1.eventually (gt_mem_nhds one_pos)).and
      ((t1'.eventually (eventually_faceRateSmall hR'L)).and
        ((t2.eventually_ge_atTop (max (Real.exp (8 * L))
          (max (Real.exp (16 * L ^ 2 * M / Real.pi))
            (Real.exp ((32 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1))))))).and
          (eventually_log_inv_ge hDpos hσ))))
  obtain ⟨ε₁, hε₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hε₁ : 0 < ε₁ := hε₁
  refine ⟨(E + 1) * (σ / 2) ^ (-κ), min ε₁ 1,
    mul_pos (by linarith) (Real.rpow_pos_of_pos (half_pos hσ) _), lt_min hε₁ one_pos,
    min_le_right _ _, ?_⟩
  intro γ₁ γ₂ h₁ h₂ ε hε hεlt hdata
  obtain ⟨e1, e2, e3, e4, e5⟩ := hsub ⟨hε, hεlt.trans_le (min_le_left _ _)⟩
  have hε1 : ε < 1 := hεlt.trans_le (min_le_right _ _)
  have hS : ∀ x, (isoMat3 γ₁ x ≠ 1 ∨ isoMat3 γ₂ x ≠ 1) → ‖x‖ ≤ R' := fun x hx =>
    hx.elim (norm_le_of_isoMat3_ne_one hXsub' h₁.supp) (norm_le_of_isoMat3_ne_one hXsub' h₂.supp)
  have hδ : 0 < D * ε ^ σ := mul_pos hDpos (Real.rpow_pos_of_pos hε _)
  have h4 : 4 * twoPassLoss L R' c_min C_max ε = D * ε ^ σ := four_twoPassLoss_eq hP hε
  have hlam : 0 ≤ twoPassLoss L R' c_min C_max ε := by linarith
  have hmain := calderon_end_to_end_log_stability_3D_H1 hX hR hXsub hRL hc_min hc_le hM₁ hM hα hSH
    hδ e4 h₁.contDiff h₂.contDiff (fun x => hc_min.trans_le (h₁.bnd x).1)
    (fun x => hc_min.trans_le (h₂.bnd x).1) h₁.supp h₂.supp h₁.bnd h₂.bnd h₁.grad h₂.grad
    h₁.pot h₂.pot h₁.sob_int h₁.sob_le h₂.sob_int h₂.sob_le
    (fun hg₁ hg₂ => by
      rw [← h4]
      exact norm_weakIsoDtNPairingC_sub_le_of_real_C2 hL hc_min h₁.contDiff.continuous
        h₂.contDiff.continuous h₁.bnd h₂.bnd hlam
        (fun g h hg hh => abs_pairing_sub_le_twoPassLoss hL hc_min
          (continuous_isoMat3 h₁.contDiff.continuous) (isAnisoElliptic_isoMat3 h₁.bnd)
          (continuous_isoMat3 h₂.contDiff.continuous) (isAnisoElliptic_isoMat3 h₂.bnd)
          hR' hR'L hc_le hS (c_D := (p 1, p 2)) (c_N := (q 1, q 2))
          (by rw [hunit]; exact hp1') (by rw [hunit]; exact hp2') (by rw [hunit]; exact hq1')
          (by rw [hunit]; exact hq2') (by rw [hunit]; exact hB₁) (by rw [hunit]; exact hB₂)
          hε hε1.le e1 e2.le e3 hdata hg hh) hg₁ hg₂)
  have hl : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε hε1)
  have hmono : Real.log (1 / (D * ε ^ σ)) ^ (-κ) ≤ (σ / 2 * Real.log (1 / ε)) ^ (-κ) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos (half_pos hσ) hl) e5 (by linarith)
  rw [Real.mul_rpow (half_pos hσ).le hl.le] at hmono
  have h0 : 0 ≤ (σ / 2) ^ (-κ) * Real.log (1 / ε) ^ (-κ) :=
    mul_nonneg (Real.rpow_nonneg (half_pos hσ).le _) (Real.rpow_nonneg hl.le _)
  calc _ ≤ E * Real.log (1 / (D * ε ^ σ)) ^ (-κ) := hmain
    _ ≤ E * ((σ / 2) ^ (-κ) * Real.log (1 / ε) ^ (-κ)) := mul_le_mul_of_nonneg_left hmono hE
    _ ≤ (E + 1) * ((σ / 2) ^ (-κ) * Real.log (1 / ε) ^ (-κ)) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    _ = _ := by ring

/-- **The dispatched log-log form (AH106a)**, a weaker consequence: `(log log (1/ε))^{-κ}`. -/
theorem tiny_disjoint_patch_loglog_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) (hM₁ : 0 ≤ M₁)
    (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) {V_D V_N : Set R3} (hVD : IsOpen V_D)
    (hVN : IsOpen V_N) (hD : ∃ p ∈ V_D, p 0 = L / 2 ∧ |p 1| < L / 2 ∧ |p 2| < L / 2)
    (hN : ∃ p ∈ V_N, p 0 = L / 2 ∧ |p 1| < L / 2 ∧ |p 2| < L / 2) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ε₀ ≤ Real.exp (-1) ∧ ∀ (γ₁ γ₂ : R3 → ℝ)
      (h₁ : AprioriClass X L c_min C_max M₁ M α S_H γ₁)
      (h₂ : AprioriClass X L c_min C_max M₁ M α S_H γ₂) (ε : ℝ), 0 < ε → ε < ε₀ →
      LocalDtNClose hL hc_min (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N ε →
      Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤
        K * Real.log (Real.log (1 / ε)) ^ (-(2 * α / (2 * α + 3))) := by
  obtain ⟨K, ε₀, hK, hε₀, -, H⟩ := tiny_disjoint_patch_log_stability_3D hX hR hXsub hRL hL hc_min
    hc_le hM₁ hM hα hSH hVD hVN hD hN
  refine ⟨K, min ε₀ (Real.exp (-1)), hK, lt_min hε₀ (Real.exp_pos _), min_le_right _ _,
    fun γ₁ γ₂ h₁ h₂ ε hε hlt hdata => ?_⟩
  refine (H γ₁ γ₂ h₁ h₂ ε hε (hlt.trans_le (min_le_left _ _)) hdata).trans ?_
  have hl : 1 < Real.log (1 / ε) := by
    have := Real.log_lt_log hε (hlt.trans_le (min_le_right _ _))
    rw [Real.log_exp] at this
    rw [one_div, Real.log_inv]; linarith
  have hll : 0 < Real.log (Real.log (1 / ε)) := Real.log_pos hl
  have hκ : 0 < 2 * α / (2 * α + 3) := by positivity
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hll
    (Real.log_le_self (by linarith)) (by linarith)) hK.le

/-- **Two disjoint discs.** The case of discs of any radius `s` around two distinct points `p`,
`q` of the open face with `2 s ≤ dist p q`: the source and receiver patches are disjoint. -/
theorem tiny_disjoint_disc_log_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) (hM₁ : 0 ≤ M₁)
    (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) {p q : R3} {s : ℝ} (hs : 0 < s)
    (hpq : 2 * s ≤ dist p q) (hp : p 0 = L / 2 ∧ |p 1| < L / 2 ∧ |p 2| < L / 2)
    (hq : q 0 = L / 2 ∧ |q 1| < L / 2 ∧ |q 2| < L / 2) :
    Disjoint (ball p s) (ball q s) ∧
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ (γ₁ γ₂ : R3 → ℝ)
      (h₁ : AprioriClass X L c_min C_max M₁ M α S_H γ₁)
      (h₂ : AprioriClass X L c_min C_max M₁ M α S_H γ₂) (ε : ℝ), 0 < ε → ε < ε₀ →
      LocalDtNClose hL hc_min (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) (ball p s) (ball q s) ε →
      Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤
        K * Real.log (1 / ε) ^ (-(2 * α / (2 * α + 3))) :=
  ⟨ball_disjoint_ball (by linarith), tiny_disjoint_patch_log_stability_3D hX hR hXsub hRL hL
    hc_min hc_le hM₁ hM hα hSH isOpen_ball isOpen_ball ⟨p, mem_ball_self hs, hp⟩
    ⟨q, mem_ball_self hs, hq⟩⟩

/-- **Uniqueness as the limit `ε → 0`** (a consistency check on the constants): if the doubly
local data agree exactly, the conductivities agree in `L²(Q_L)`. -/
theorem tiny_disjoint_patch_uniqueness_3D {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) (hM₁ : 0 ≤ M₁)
    (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) {V_D V_N : Set R3} (hVD : IsOpen V_D)
    (hVN : IsOpen V_N) (hD : ∃ p ∈ V_D, p 0 = L / 2 ∧ |p 1| < L / 2 ∧ |p 2| < L / 2)
    (hN : ∃ p ∈ V_N, p 0 = L / 2 ∧ |p 1| < L / 2 ∧ |p 2| < L / 2) {γ₁ γ₂ : R3 → ℝ}
    (h₁ : AprioriClass X L c_min C_max M₁ M α S_H γ₁)
    (h₂ : AprioriClass X L c_min C_max M₁ M α S_H γ₂)
    (hdata : LocalDtNClose hL hc_min (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N 0) :
    Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) = 0 := by
  obtain ⟨K, ε₀, hK, hε₀, -, H⟩ := tiny_disjoint_patch_log_stability_3D hX hR hXsub hRL hL hc_min
    hc_le hM₁ hM hα hSH hVD hVN hD hN
  refine le_antisymm ?_ (Real.sqrt_nonneg _)
  have hκ : 0 < 2 * α / (2 * α + 3) := by positivity
  have hlim : Tendsto (fun ε : ℝ => K * Real.log (1 / ε) ^ (-(2 * α / (2 * α + 3))))
      (𝓝[>] 0) (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hκ).comp tendsto_log_inv).const_mul K
    rwa [mul_zero] at this
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  refine H γ₁ γ₂ h₁ h₂ ε hε.1 hε.2 fun g h hg hh hgV hhV => (hdata g h hg hh hgV hhV).trans ?_
  have := mul_nonneg (mul_nonneg hε.1.le (Real.sqrt_nonneg (h1ValNormSq L (embH1 L hL g
    (contDiff_one_of_top hg)) + h1GradNormSq L (embH1 L hL g (contDiff_one_of_top hg)))))
    (Real.sqrt_nonneg (h1ValNormSq L (embH1 L hL h (contDiff_one_of_top hh)) +
      h1GradNormSq L (embH1 L hL h (contDiff_one_of_top hh))))
  simpa [zero_mul] using this

end MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D
