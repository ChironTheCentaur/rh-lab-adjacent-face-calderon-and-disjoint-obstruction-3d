/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D
public import MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D

/-!
# Logarithmic stability of 3D Calderón from tiny patches on any two faces (AH106a, second rung)

`TinyDisjointPatchLogStability3D` needs both patches on the face `{x₀ = L/2}` of the box
`Q_L = (-L/2, L/2]³`. Here the source patch `V_D` and the receiver patch `V_N` are arbitrary open
sets, each containing at least one point of `∂Q_L`: the two points may lie on any two of the six
faces, adjacent, opposite or equal, and on edges or corners.

## Result

`any_face_patch_log_stability_3D`: for conductivities of the class `AprioriClass` (equal to `1`
off `X ⊆ B̄(0, R)`, `2R < L`) there are `K, ε₀ > 0`, depending only on the patches, the box and the
class, such that `ε < ε₀` and `LocalDtNClose … V_D V_N ε` give

`‖γ₁ - γ₂‖_{L²(Q_L)} ≤ K (log (1/ε))^{-κ}`, `κ = 2α/(2α + 3)`.

The rate is the one of the single-face theorem; nothing is lost by changing faces.
`any_face_disc_log_stability_3D` is the case of two discs, and `any_face_patch_uniqueness_3D` the
limit `ε → 0`.

## Route

The two passes of the single-face proof are independent of each other: pass 1 only uses the
receiver patch, pass 2 only the source patch, and each gives control of **all** `C²` outputs, a
class which does not refer to a face. So it is enough to have one pass for a patch on each face.
That is the front-face pass for the conductivity `γ ∘ T`, where `T = faceIso j σ` is the signed
coordinate permutation taking the front face to the face `(j, σ)`:

* `weakAnisoDtNPairing_pullback`: `⟨Λ_{γ∘T} (g∘T), h∘T⟩ = ⟨Λ_γ g, h⟩`, proved for the weak
  `H¹(Q_L)` pairing through `pullbackH1Face`;
* `abs_pairing_sub_le_offLam_face`: one pass with the patch on the face `(j, σ)`, with the
  constants of the front face;
* `abs_pairing_sub_le_twoPassLoss_faces`: the two passes, with two different symmetries.

## What is not claimed

* The conductivities are assumed known (`= 1`) outside `B̄(0, R)`, and in the a priori class. The
  case with no known collar is not treated.
* `K`, `ε₀` are not computed, and the norm is `L²`.
* As in the single-face file, the rate is not new: see Alessandrini and Kim (arXiv 1202.5485,
  Theorem 2.5) for one logarithm with a known collar and one common boundary portion.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D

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

/-! ## The pullback of `H¹(Q_L)` along a symmetry of the cube -/

/-- The sign of the coordinate `k` in `faceIso j σ`. -/
def faceSign (σ : Bool) (k : Fin 3) : ℝ := if k = 0 ∧ !σ then -1 else 1

theorem faceSign_mul_self (σ : Bool) (k : Fin 3) : faceSign σ k * faceSign σ k = 1 := by
  unfold faceSign; split_ifs <;> norm_num

theorem contDiff_comp_faceIso {n : WithTop ℕ∞} (j : Fin 3) (σ : Bool) {f : R3 → ℝ}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (f ∘ faceIso j σ) :=
  hf.comp (faceIso j σ).toContinuousLinearEquiv.contDiff

theorem contDiff_comp_faceIso_symm {n : WithTop ℕ∞} (j : Fin 3) (σ : Bool) {f : R3 → ℝ}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (f ∘ (faceIso j σ).symm) :=
  hf.comp (faceIso j σ).symm.toContinuousLinearEquiv.contDiff

/-- The coordinates of the pullback: the value is `u ∘ T`, the gradient is permuted and signed. -/
theorem pullbackH1Face_ae {L : ℝ} (hL : 0 < L) (j : Fin 3) (σ : Bool) (u : H1Box3 L) :
    ∀ᵐ x ∂(μBox3 L),
      ((pullbackH1Face hL j σ u).1 x : EuclideanSpace ℝ (Fin 4)) 0 =
        (u.1 (faceIso j σ x) : EuclideanSpace ℝ (Fin 4)) 0 ∧
      ∀ i : Fin 3, ((pullbackH1Face hL j σ u).1 x : EuclideanSpace ℝ (Fin 4)) i.succ =
        faceSign σ i *
          (u.1 (faceIso j σ x) : EuclideanSpace ℝ (Fin 4)) (Equiv.swap 0 j i).succ := by
  have hmp := measurePreserving_faceIso (L := L) j σ
  let J4 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin 4 =>
        Fin.cases (EuclideanSpace.proj (0 : Fin 4))
          (fun i : Fin 3 => (if i = 0 ∧ !σ then (-1 : ℝ) else 1) •
            EuclideanSpace.proj (Equiv.swap 0 j i).succ) k)
  filter_upwards [J4.coeFn_compLpL (Lp.compMeasurePreserving (faceIso j σ) hmp u.1),
    Lp.coeFn_compMeasurePreserving u.1 hmp] with x hx1 hx2
  have hx : (pullbackH1Face hL j σ u).1 x = J4 (u.1 (faceIso j σ x)) := by
    change (J4.compLpL 2 (μBox3 L) (Lp.compMeasurePreserving (faceIso j σ) hmp u.1)) x = _
    rw [hx1, hx2]; rfl
  rw [hx]
  exact ⟨rfl, fun i => rfl⟩

theorem pullbackH1Face_sub {L : ℝ} (hL : 0 < L) (j : Fin 3) (σ : Bool) (u v : H1Box3 L) :
    pullbackH1Face hL j σ (u - v) = pullbackH1Face hL j σ u - pullbackH1Face hL j σ v := by
  apply Subtype.ext; apply Lp.ext
  have hmp := measurePreserving_faceIso (L := L) j σ
  filter_upwards [pullbackH1Face_ae hL j σ (u - v), pullbackH1Face_ae hL j σ u,
    pullbackH1Face_ae hL j σ v, hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub u.1 v.1),
    Lp.coeFn_sub (pullbackH1Face hL j σ u).1 (pullbackH1Face hL j σ v).1] with x h1 h2 h3 h4 h5
  have h4' : (u - v).1 (faceIso j σ x) = u.1 (faceIso j σ x) - v.1 (faceIso j σ x) := h4
  have h5' : (pullbackH1Face hL j σ u - pullbackH1Face hL j σ v).1 x =
      (pullbackH1Face hL j σ u).1 x - (pullbackH1Face hL j σ v).1 x := h5
  rw [h5']
  ext k
  refine Fin.cases ?_ (fun i => ?_) k
  · rw [h1.1, h4', PiLp.sub_apply, PiLp.sub_apply, h2.1, h3.1]
  · rw [h1.2 i, h4', PiLp.sub_apply, PiLp.sub_apply, h2.2 i, h3.2 i]; ring

/-- The pullback is an isometry of `H¹(Q_L)`. -/
theorem norm_pullbackH1Face {L : ℝ} (hL : 0 < L) (j : Fin 3) (σ : Bool) (u : H1Box3 L) :
    ‖pullbackH1Face hL j σ u‖ = ‖u‖ := by
  have hmp := measurePreserving_faceIso (L := L) j σ
  have h1 : ‖(pullbackH1Face hL j σ u).1‖ =
      ‖Lp.compMeasurePreserving (faceIso j σ) hmp u.1‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
      (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [pullbackH1Face_ae hL j σ u, Lp.coeFn_compMeasurePreserving u.1 hmp]
      with x hx hx2
    have hx2' : (Lp.compMeasurePreserving (faceIso j σ) hmp u.1) x = u.1 (faceIso j σ x) := hx2
    rw [hx2', EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succ,
      Fin.sum_univ_succ (n := 3), hx.1]
    congr 2
    rw [← Equiv.sum_comp (Equiv.swap 0 j)
      (fun i : Fin 3 => ‖(u.1 (faceIso j σ x) : EuclideanSpace ℝ (Fin 4)) i.succ‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx.2 i, norm_mul, mul_pow, Real.norm_eq_abs (faceSign σ i), sq_abs, sq,
      faceSign_mul_self, one_mul]
  exact h1.trans (Lp.norm_compMeasurePreserving u.1 hmp)

theorem boxNorm_eq_norm {L : ℝ} (u : H1Box3 L) : boxNorm L u = ‖u‖ := by
  unfold boxNorm
  rw [← h1_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]

theorem gradVec_comp_faceIso (j : Fin 3) (σ : Bool) {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (x : R3)
    (i : Fin 3) : gradVec (f ∘ faceIso j σ) x i =
      faceSign σ i * gradVec f (faceIso j σ x) (Equiv.swap 0 j i) := by
  unfold gradVec
  have hcomp := (hf.differentiable one_ne_zero (faceIso j σ x)).hasFDerivAt.comp x
    (faceIso j σ).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hT : faceIso j σ (EuclideanSpace.single i (1 : ℝ)) =
      faceSign σ i • EuclideanSpace.single (Equiv.swap 0 j i) (1 : ℝ) := by
    ext m
    rw [faceIso_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, PiLp.single_apply]
    by_cases hm : m = Equiv.swap 0 j i
    · subst hm; simp [faceSign, Equiv.swap_apply_self]
    · have hne : Equiv.swap 0 j m ≠ i := fun h => hm (by rw [← h, Equiv.swap_apply_self])
      simp [hm, hne]
  change fderiv ℝ f (faceIso j σ x) (faceIso j σ (EuclideanSpace.single i (1 : ℝ))) = _
  rw [hT, map_smul, smul_eq_mul]

/-- The pullback of a `C¹` function is the composition with `T`. -/
theorem pullbackH1Face_embH1 {L : ℝ} (hL : 0 < L) (j : Fin 3) (σ : Bool) {f : R3 → ℝ}
    (hf : ContDiff ℝ 1 f) : pullbackH1Face hL j σ (embH1 L hL f hf) =
      embH1 L hL (f ∘ faceIso j σ) (contDiff_comp_faceIso j σ hf) := by
  apply Subtype.ext; apply Lp.ext
  have hmp := measurePreserving_faceIso (L := L) j σ
  filter_upwards [pullbackH1Face_ae hL j σ (embH1 L hL f hf),
    hmp.quasiMeasurePreserving.ae_eq_comp
      (memLp_two_μBox3_of_continuous L (continuous_jet4 hf)).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L
      (continuous_jet4 (contDiff_comp_faceIso j σ hf))).coeFn_toLp] with x h1 h2 h3
  have h2' : (embH1 L hL f hf).1 (faceIso j σ x) = jet4 f (faceIso j σ x) := h2
  have h3' : (embH1 L hL (f ∘ faceIso j σ) (contDiff_comp_faceIso j σ hf)).1 x =
      jet4 (f ∘ faceIso j σ) x := h3
  rw [h3']
  ext k
  refine Fin.cases ?_ (fun i => ?_) k
  · rw [h1.1, h2']; rfl
  · rw [h1.2 i, h2']
    exact (gradVec_comp_faceIso j σ hf x i).symm

theorem embH1_congr {L : ℝ} (hL : 0 < L) {f g : R3 → ℝ} (h : f = g) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) : embH1 L hL f hf = embH1 L hL g hg := by
  subst h; rfl

/-- The pullback of `f ∘ T⁻¹` is `f`. -/
theorem pullbackH1Face_embH1_symm {L : ℝ} (hL : 0 < L) (j : Fin 3) (σ : Bool) {f : R3 → ℝ}
    (hf : ContDiff ℝ 1 f) :
    pullbackH1Face hL j σ (embH1 L hL (f ∘ (faceIso j σ).symm)
      (contDiff_comp_faceIso_symm j σ hf)) = embH1 L hL f hf := by
  rw [pullbackH1Face_embH1]
  exact embH1_congr hL (by ext x; simp) _ _

theorem isoMat3_mulVec_dot (γ : R3 → ℝ) (x : R3) (a b : Fin 3 → ℝ) :
    dotProduct a ((isoMat3 γ x).mulVec b) = ∑ i, γ x * (a i * b i) := by
  simp only [isoMat3, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The energy form is invariant: `B_{γ∘T}(u∘T, v∘T) = B_γ(u, v)`. -/
theorem h1AnisoBilin_pullback {L : ℝ} (hL : 0 < L) (j : Fin 3) (σ : Bool) (γ : R3 → ℝ)
    (u v : H1Box3 L) :
    h1AnisoBilin L (isoMat3 (γ ∘ faceIso j σ)) (pullbackH1Face hL j σ u)
      (pullbackH1Face hL j σ v) = h1AnisoBilin L (isoMat3 γ) u v := by
  have hmp := measurePreserving_faceIso (L := L) j σ
  unfold h1AnisoBilin
  simp only [isoMat3_mulVec_dot]
  rw [← hmp.integral_comp (faceIso j σ).toHomeomorph.measurableEmbedding (fun y =>
    ∑ i : Fin 3, γ y * ((u.1 y : EuclideanSpace ℝ (Fin 4)) i.succ *
      (v.1 y : EuclideanSpace ℝ (Fin 4)) i.succ))]
  refine integral_congr_ae ?_
  filter_upwards [pullbackH1Face_ae hL j σ u, pullbackH1Face_ae hL j σ v] with x hu hv
  rw [← Equiv.sum_comp (Equiv.swap 0 j) (fun i : Fin 3 => γ (faceIso j σ x) *
    ((u.1 (faceIso j σ x) : EuclideanSpace ℝ (Fin 4)) i.succ *
      (v.1 (faceIso j σ x) : EuclideanSpace ℝ (Fin 4)) i.succ))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hu.2 i, hv.2 i, Function.comp_apply]
  have := faceSign_mul_self σ i
  linear_combination (γ (faceIso j σ x) * ((u.1 (faceIso j σ x) : EuclideanSpace ℝ (Fin 4))
    (Equiv.swap 0 j i).succ * (v.1 (faceIso j σ x) : EuclideanSpace ℝ (Fin 4))
    (Equiv.swap 0 j i).succ)) * this

section Pairing

variable {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)

/-- The weak DtN pairing of the isotropic conductivity `γ`. -/
abbrev isoPairing {γ : R3 → ℝ} (hγ : Continuous γ) (hb : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (g h : H1Box3 L) : ℝ :=
  weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) g h

/-- **Invariance of the DtN pairing under the symmetries of the cube**:
`⟨Λ_{γ∘T} (g∘T), h∘T⟩ = ⟨Λ_γ g, h⟩`. -/
theorem weakAnisoDtNPairing_pullback (j : Fin 3) (σ : Bool) {γ : R3 → ℝ} (hγ : Continuous γ)
    (hb : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) (g h : H1Box3 L) :
    isoPairing hL hc_min (hγ.comp (faceIso j σ).continuous) (fun x => hb (faceIso j σ x))
        (pullbackH1Face hL j σ g) (pullbackH1Face hL j σ h) =
      isoPairing hL hc_min hγ hb g h := by
  have hlift : pullbackH1Face hL j σ (weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ)
      (isAnisoElliptic_isoMat3 hb) g) = weakAnisoDirichletLift hL hc_min
        (continuous_isoMat3 (hγ.comp (faceIso j σ).continuous))
        (isAnisoElliptic_isoMat3 (γ := γ ∘ faceIso j σ) (fun x => hb (faceIso j σ x)))
        (pullbackH1Face hL j σ g) := by
    refine weakAnisoDirichletLift_unique hL hc_min _ _ ?_ ?_
    · rw [← pullbackH1Face_sub]
      exact (pullbackH1Face_props hL j σ (weakAnisoDirichletLift_sub_mem hL hc_min _ _ g)).1
    · refine H10Box3_closed_prop hL (isClosed_eq
        (continuous_h1AnisoBilin_right hc_min
          (continuous_isoMat3 (hγ.comp (faceIso j σ).continuous))
          (isAnisoElliptic_isoMat3 (γ := γ ∘ faceIso j σ) (fun x => hb (faceIso j σ x))) _)
        continuous_const) fun e he hbe => ?_
      rw [← pullbackH1Face_embH1_symm hL j σ (he.of_le (by norm_num)), h1AnisoBilin_pullback]
      exact weakAnisoDirichletLift_harmonic hL hc_min _ _ g _
        (embH1_mem_H10Box3 hL (contDiff_comp_faceIso_symm j σ he)
          (vanishesBoxBdryR_comp_faceIso_symm hL j σ he.continuous hbe))
  unfold isoPairing weakAnisoDtNPairing
  rw [← hlift, h1AnisoBilin_pullback]

/-! ## One pass on any face -/

/-- The patch tests of the face `(j, σ)`: `patchTest ∘ T⁻¹`. -/
def facePatchTest (L R₀ : ℝ) (j : Fin 3) (σ : Bool) (y₀ : ℝ × ℝ) (r : ℝ) : R3 → ℝ :=
  patchTest L R₀ y₀ r ∘ (faceIso j σ).symm

theorem contDiff_facePatchTest (L R₀ : ℝ) (j : Fin 3) (σ : Bool) (y₀ : ℝ × ℝ) (r : ℝ) :
    ContDiff ℝ ∞ (facePatchTest L R₀ j σ y₀ r) :=
  contDiff_comp_faceIso_symm j σ (contDiff_patchTest L R₀ y₀ r)

theorem pullback_facePatchTest (R₀ : ℝ) (j : Fin 3) (σ : Bool) (y₀ : ℝ × ℝ) (r : ℝ) :
    pullbackH1Face hL j σ (embH1 L hL (facePatchTest L R₀ j σ y₀ r)
        (contDiff_one_of_top (contDiff_facePatchTest L R₀ j σ y₀ r))) =
      embH1 L hL (patchTest L R₀ y₀ r) (contDiff_one_of_top (contDiff_patchTest L R₀ y₀ r)) :=
  pullbackH1Face_embH1_symm hL j σ (contDiff_one_of_top (contDiff_patchTest L R₀ y₀ r))

theorem boxNorm_facePatchTest_le {R₀ : ℝ} (hR₀ : R₀ < L / 2) (j : Fin 3) (σ : Bool)
    (y₀ : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    boxNorm L (embH1 L hL (facePatchTest L R₀ j σ y₀ r)
        (contDiff_one_of_top (contDiff_facePatchTest L R₀ j σ y₀ r))) ≤
      patchTestConst L R₀ r := by
  rw [boxNorm_eq_norm, ← norm_pullbackH1Face hL j σ, pullback_facePatchTest,
    ← boxNorm_eq_norm]
  exact norm_patchTest_le hL hR₀ y₀ hr

theorem isoMat3_comp (γ : R3 → ℝ) (T : R3 → R3) (x : R3) :
    isoMat3 (γ ∘ T) x = isoMat3 γ (T x) := rfl

/-- **One pass with the patch on the face `(j, σ)`.** For one fixed input `g`, the face patch
tests around `T(L/2, c₁, c₂)` control the pairing against every `C²` function, with the loss of
the front face. -/
theorem abs_pairing_sub_le_offLam_face {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hγ₂ : Continuous γ₂)
    (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max) (j : Fin 3) (σ : Bool)
    {c : ℝ × ℝ} {R : ℝ} (hR : 0 < R) (hRL : 2 * R < L)
    (hc_le : c_min ≤ C_max) (hc₁ : |c.1| + 2 * lossUnit L R ≤ L / 2)
    (hc₂ : |c.2| + 2 * lossUnit L R ≤ L / 2)
    (hS : ∀ x, (isoMat3 γ₁ x ≠ 1 ∨ isoMat3 γ₂ x ≠ 1) → ‖x‖ ≤ R) (g : H1Box3 L)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hsm : FaceRateSmall L R ε)
    (hdata : ∀ (y₀ : ℝ × ℝ) (r : ℝ), 0 < r → r ≤ lossUnit L R → |y₀.1 - c.1| ≤ frontR₃ L R →
      |y₀.2 - c.2| ≤ frontR₃ L R →
      |isoPairing hL hc_min hγ₁ hb₁ g (embH1 L hL (facePatchTest L (lossR₀ L R) j σ y₀ r)
            (contDiff_one_of_top (contDiff_facePatchTest L (lossR₀ L R) j σ y₀ r))) -
          isoPairing hL hc_min hγ₂ hb₂ g (embH1 L hL (facePatchTest L (lossR₀ L R) j σ y₀ r)
            (contDiff_one_of_top (contDiff_facePatchTest L (lossR₀ L R) j σ y₀ r)))| ≤
        ε * boxNorm L g * patchTestConst L (lossR₀ L R) r)
    {h : R3 → ℝ} (hh : ContDiff ℝ 2 h) :
    |isoPairing hL hc_min hγ₁ hb₁ g (embH1 L hL h (hh.of_le (by norm_num))) -
        isoPairing hL hc_min hγ₂ hb₂ g (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      offLam L R c_min C_max ε * boxNorm L g *
        boxNorm L (embH1 L hL h (hh.of_le (by norm_num))) := by
  have hS' : ∀ x, (isoMat3 (γ₁ ∘ faceIso j σ) x ≠ 1 ∨ isoMat3 (γ₂ ∘ faceIso j σ) x ≠ 1) →
      ‖x‖ ≤ R := fun x hx => by
    rw [← (faceIso j σ).norm_map x]
    exact hS _ hx
  have hng : boxNorm L (pullbackH1Face hL j σ g) = boxNorm L g := by
    rw [boxNorm_eq_norm, boxNorm_eq_norm, norm_pullbackH1Face]
  have key := abs_pairing_sub_le_offLam hL hc_min
    (continuous_isoMat3 (hγ₁.comp (faceIso j σ).continuous))
    (isAnisoElliptic_isoMat3 (γ := γ₁ ∘ faceIso j σ) (fun x => hb₁ (faceIso j σ x)))
    (continuous_isoMat3 (hγ₂.comp (faceIso j σ).continuous))
    (isAnisoElliptic_isoMat3 (γ := γ₂ ∘ faceIso j σ) (fun x => hb₂ (faceIso j σ x)))
    hR hRL hc_le hc₁ hc₂ hS' (pullbackH1Face hL j σ g) hε hε1 hsm
    (fun y₀ r hr hru h1 h2 => by
      have h0 := hdata y₀ r hr hru h1 h2
      rw [← weakAnisoDtNPairing_pullback hL hc_min j σ hγ₁ hb₁,
        ← weakAnisoDtNPairing_pullback hL hc_min j σ hγ₂ hb₂, pullback_facePatchTest,
        ← hng] at h0
      exact h0) (contDiff_comp_faceIso j σ hh)
  have he : embH1 L hL (h ∘ faceIso j σ) ((contDiff_comp_faceIso j σ hh).of_le (by norm_num)) =
      pullbackH1Face hL j σ (embH1 L hL h (hh.of_le (by norm_num))) :=
    (pullbackH1Face_embH1 hL j σ (hh.of_le (by norm_num))).symm
  rw [he] at key
  have hnh : boxNorm L (pullbackH1Face hL j σ (embH1 L hL h (hh.of_le (by norm_num)))) =
      boxNorm L (embH1 L hL h (hh.of_le (by norm_num))) := by
    rw [boxNorm_eq_norm, boxNorm_eq_norm, norm_pullbackH1Face]
  rw [← weakAnisoDtNPairing_pullback hL hc_min j σ hγ₁ hb₁,
    ← weakAnisoDtNPairing_pullback hL hc_min j σ hγ₂ hb₂, ← hng, ← hnh]
  exact key

theorem abs_faceIso_symm_apply (j : Fin 3) (σ : Bool) (x : R3) (k : Fin 3) :
    |(faceIso j σ).symm x k| = |x (Equiv.swap 0 j k)| := by
  rw [faceIso_symm_apply, abs_mul]
  split_ifs <;> simp

/-- The face patch tests live on the patch `V` when the front ones live on `T⁻¹ V`. -/
theorem vanishesOffPatch_comp_symm (j : Fin 3) (σ : Bool) {V : Set R3} {f : R3 → ℝ}
    (hf : VanishesOffPatch L (faceIso j σ ⁻¹' V) f) :
    VanishesOffPatch L V (f ∘ (faceIso j σ).symm) := by
  rintro x hx ⟨i, hi⟩ hxV
  refine hf _ (fun k => ?_) ⟨Equiv.swap 0 j i, ?_⟩ ?_
  · rw [abs_faceIso_symm_apply]; exact hx _
  · rw [abs_faceIso_symm_apply, Equiv.swap_apply_self]; exact hi
  · simpa using hxV

/-! ## Two passes on two faces -/

/-- **Two passes, two faces.** Data on a source patch of the face `(i, σi)` and a receiver patch
of the face `(j, σj)` control the DtN pairing difference for all `C²` inputs and outputs, with
the loss `twoPassLoss` of the single-face case. Pass 1 uses the symmetry of the receiver face,
pass 2 that of the source face. -/
theorem abs_pairing_sub_le_twoPassLoss_faces {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hγ₂ : Continuous γ₂)
    (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max) (i j : Fin 3) (σi σj : Bool) {R : ℝ} (hR : 0 < R)
    (hRL : 2 * R < L) (hc_le : c_min ≤ C_max)
    (hS : ∀ x, (isoMat3 γ₁ x ≠ 1 ∨ isoMat3 γ₂ x ≠ 1) → ‖x‖ ≤ R) {c_D c_N : ℝ × ℝ}
    (hD₁ : |c_D.1| + 2 * lossUnit L R ≤ L / 2) (hD₂ : |c_D.2| + 2 * lossUnit L R ≤ L / 2)
    (hN₁ : |c_N.1| + 2 * lossUnit L R ≤ L / 2) (hN₂ : |c_N.2| + 2 * lossUnit L R ≤ L / 2)
    {V_D V_N : Set R3} (hVD : ball (faceAt L c_D) (4 * lossUnit L R) ⊆ faceIso i σi ⁻¹' V_D)
    (hVN : ball (faceAt L c_N) (4 * lossUnit L R) ⊆ faceIso j σj ⁻¹' V_N)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hsm : FaceRateSmall L R ε)
    (hε2 : passConst L R c_min C_max * ε ^ passExp L R ≤ 1)
    (hsm2 : FaceRateSmall L R (passConst L R c_min C_max * ε ^ passExp L R))
    (hdata : LocalDtNClose hL hc_min (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
      (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N ε)
    {g h : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) :
    |isoPairing hL hc_min hγ₁ hb₁ (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) -
        isoPairing hL hc_min hγ₂ hb₂ (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      twoPassLoss L R c_min C_max ε * boxNorm L (embH1 L hL g (hg.of_le (by norm_num))) *
        boxNorm L (embH1 L hL h (hh.of_le (by norm_num))) := by
  have hR₀ := lossR₀_lt hRL
  have hP := passConst_pos hR hRL hL hc_min hc_le
  have hn : ∀ u : H1Box3 L, 0 ≤ boxNorm L u := fun u => Real.sqrt_nonneg _
  set ε₂ := passConst L R c_min C_max * ε ^ passExp L R with hε₂_def
  have hε₂ : 0 < ε₂ := mul_pos hP (Real.rpow_pos_of_pos hε _)
  -- first pass: a source patch test against every `C²` output
  have hpass1 : ∀ (y : ℝ × ℝ) (s : ℝ), 0 < s → s ≤ lossUnit L R → |y.1 - c_D.1| ≤ frontR₃ L R →
      |y.2 - c_D.2| ≤ frontR₃ L R → ∀ {f : R3 → ℝ} (hf : ContDiff ℝ 2 f),
      |isoPairing hL hc_min hγ₁ hb₁ (embH1 L hL (facePatchTest L (lossR₀ L R) i σi y s)
            (contDiff_one_of_top (contDiff_facePatchTest L (lossR₀ L R) i σi y s)))
            (embH1 L hL f (hf.of_le (by norm_num))) -
          isoPairing hL hc_min hγ₂ hb₂ (embH1 L hL (facePatchTest L (lossR₀ L R) i σi y s)
            (contDiff_one_of_top (contDiff_facePatchTest L (lossR₀ L R) i σi y s)))
            (embH1 L hL f (hf.of_le (by norm_num)))| ≤
        ε₂ * boxNorm L (embH1 L hL (facePatchTest L (lossR₀ L R) i σi y s)
            (contDiff_one_of_top (contDiff_facePatchTest L (lossR₀ L R) i σi y s))) *
          boxNorm L (embH1 L hL f (hf.of_le (by norm_num))) := by
    intro y s hs hsu hy1 hy2 f hf
    refine (abs_pairing_sub_le_offLam_face hL hc_min hγ₁ hb₁ hγ₂ hb₂ j σj hR hRL hc_le hN₁ hN₂ hS
      _ hε hε1 hsm (fun y₀ r hr hru h1 h2 => ?_) hf).trans ?_
    · refine (hdata _ _ (contDiff_facePatchTest L (lossR₀ L R) i σi y s)
        (contDiff_facePatchTest L (lossR₀ L R) j σj y₀ r)
        (vanishesOffPatch_comp_symm i σi
          (vanishesOffPatch_patchTest hR hRL hD₁ hD₂ hVD hs hsu hy1 hy2))
        (vanishesOffPatch_comp_symm j σj
          (vanishesOffPatch_patchTest hR hRL hN₁ hN₂ hVN hr hru h1 h2))).trans ?_
      exact mul_le_mul_of_nonneg_left (boxNorm_facePatchTest_le hL hR₀ j σj y₀ hr)
        (mul_nonneg hε.le (hn _))
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (offLam_le hRL hL hε) (hn _)) (hn _)
  -- second pass, with `h` as the fixed input
  have hsymm : ∀ a b : H1Box3 L,
      isoPairing hL hc_min hγ₁ hb₁ a b - isoPairing hL hc_min hγ₂ hb₂ a b =
        isoPairing hL hc_min hγ₁ hb₁ b a - isoPairing hL hc_min hγ₂ hb₂ b a :=
    fun a b => by
      unfold isoPairing
      rw [weakAnisoDtNPairing_symm hL hc_min _ (isAnisoElliptic_isoMat3 hb₁) a b,
        weakAnisoDtNPairing_symm hL hc_min _ (isAnisoElliptic_isoMat3 hb₂) a b]
  rw [hsymm]
  refine (abs_pairing_sub_le_offLam_face hL hc_min hγ₁ hb₁ hγ₂ hb₂ i σi hR hRL hc_le hD₁ hD₂ hS _
    hε₂ hε2 hsm2 (fun y₀ r hr hru h1 h2 => ?_) hg).trans ?_
  · rw [hsymm]
    refine (hpass1 y₀ r hr hru h1 h2 hh).trans ?_
    have := mul_le_mul_of_nonneg_left (boxNorm_facePatchTest_le hL hR₀ i σi y₀ hr)
      (mul_nonneg hε₂.le (hn (embH1 L hL h (hh.of_le (by norm_num)))))
    linarith
  · have hlam := offLam_le (c_min := c_min) (C_max := C_max) hRL hL hε₂
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlam
      (hn (embH1 L hL h (hh.of_le (by norm_num))))) (hn (embH1 L hL g (hg.of_le (by norm_num))))
    unfold twoPassLoss
    rw [← hε₂_def]
    linarith

end Pairing

/-! ## Boundary points and the stability theorem -/

/-- `p` is a point of the boundary of the closed box `[-L/2, L/2]³` (faces, edges, corners). -/
def IsBoxBdryPoint (L : ℝ) (p : R3) : Prop := (∀ k, |p k| ≤ L / 2) ∧ ∃ k, |p k| = L / 2

/-- An open set containing a boundary point of the box contains, after a symmetry of the cube, a
point of the open front face. -/
theorem exists_front_point {L : ℝ} (hL : 0 < L) {V : Set R3} (hV : IsOpen V)
    (h : ∃ p ∈ V, IsBoxBdryPoint L p) :
    ∃ (j : Fin 3) (σ : Bool), ∃ q ∈ faceIso j σ ⁻¹' V,
      q 0 = L / 2 ∧ |q 1| < L / 2 ∧ |q 2| < L / 2 := by
  obtain ⟨p, hpV, hp, k, hk⟩ := h
  -- move the other coordinates slightly inwards
  let m : ℝ → R3 := fun t => WithLp.toLp 2 (fun a => if a = k then p a else (1 - t) * p a)
  have hm : Continuous m := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
    by_cases ha : a = k
    · simp only [ha, ↓reduceIte]; exact continuous_const
    · simp only [ha, ↓reduceIte]; fun_prop
  have hm0 : m 0 = p := by ext a; simp [m]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), m t ∈ V :=
    (hm.continuousAt.eventually_mem (hV.mem_nhds (by rwa [hm0]))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, htV, ht0, ht1⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
  have hmk : m t k = p k := by simp [m]
  have hma : ∀ a, a ≠ k → |m t a| < L / 2 := fun a ha => by
    have h1 : m t a = (1 - t) * p a := by simp [m, ha]
    rw [h1, abs_mul, abs_of_pos (by linarith)]
    have := hp a
    nlinarith [abs_nonneg (p a)]
  have hq : ∀ σ : Bool, ∀ a : Fin 3, a ≠ 0 → |(faceIso k σ).symm (m t) a| < L / 2 :=
    fun σ a ha => by
      rw [abs_faceIso_symm_apply]
      refine hma _ fun h => ha ?_
      have := congrArg (Equiv.swap 0 k) h
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
  have hmem : ∀ σ : Bool, (faceIso k σ).symm (m t) ∈ faceIso k σ ⁻¹' V := fun σ => by
    simpa using htV
  rcases le_total 0 (p k) with h0 | h0
  · rw [abs_of_nonneg h0] at hk
    refine ⟨k, true, _, hmem true, ?_, hq true 1 (by decide), hq true 2 (by decide)⟩
    rw [faceIso_symm_apply, Equiv.swap_apply_left, hmk, hk]; simp
  · rw [abs_of_nonpos h0] at hk
    refine ⟨k, false, _, hmem false, ?_, hq false 1 (by decide), hq false 2 (by decide)⟩
    rw [faceIso_symm_apply, Equiv.swap_apply_left, hmk]; simp [hk]

/-- **Logarithmic stability of 3D Calderón from two arbitrarily small patches on any faces
(AH106a, second rung).** Let `V_D`, `V_N` be any open sets, each containing at least one point of
the boundary of the box; the two points may lie on different faces, and the sets may be as small
as one likes and disjoint. There are `K` and `ε₀ > 0`, depending only on the patches, the box and
the a priori class, such that for any two conductivities of the class and any `ε < ε₀`: if the
DtN pairings differ by at most `ε ‖g‖ ‖h‖` for inputs `g` living on `V_D` and outputs `h` living
on `V_N`, then `‖γ₁ - γ₂‖_{L²(Q_L)} ≤ K (log (1/ε))^{-κ}`, `κ = 2α/(2α+3)`.

The conductivities are known (`= 1`) outside `B̄(0, R)`, `2R < L`. -/
theorem any_face_patch_log_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) (hM₁ : 0 ≤ M₁)
    (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) {V_D V_N : Set R3} (hVD : IsOpen V_D)
    (hVN : IsOpen V_N) (hD : ∃ p ∈ V_D, IsBoxBdryPoint L p)
    (hN : ∃ p ∈ V_N, IsBoxBdryPoint L p) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ (γ₁ γ₂ : R3 → ℝ)
      (h₁ : AprioriClass X L c_min C_max M₁ M α S_H γ₁)
      (h₂ : AprioriClass X L c_min C_max M₁ M α S_H γ₂) (ε : ℝ), 0 < ε → ε < ε₀ →
      LocalDtNClose hL hc_min (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N ε →
      Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤
        K * Real.log (1 / ε) ^ (-(2 * α / (2 * α + 3))) := by
  obtain ⟨i, σi, p, hpV, hp0, hp1, hp2⟩ := exists_front_point hL hVD hD
  obtain ⟨j, σj, q, hqV, hq0, hq1, hq2⟩ := exists_front_point hL hVN hN
  obtain ⟨s₁, hs₁, H₁⟩ := exists_patch_unit
    (hVD.preimage (faceIso i σi).continuous) hpV hp0 hp1 hp2
  obtain ⟨s₂, hs₂, H₂⟩ := exists_patch_unit
    (hVN.preimage (faceIso j σj).continuous) hqV hq0 hq1 hq2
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
        (fun g h hg hh => abs_pairing_sub_le_twoPassLoss_faces hL hc_min
          h₁.contDiff.continuous h₁.bnd h₂.contDiff.continuous h₂.bnd i j σi σj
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

/-- **Two discs on any two faces.** The case of balls of any radius `s` around two boundary
points `p`, `q` of the box, which may lie on different faces. -/
theorem any_face_disc_log_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) (hM₁ : 0 ≤ M₁)
    (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) {p q : R3} {s : ℝ} (hs : 0 < s)
    (hp : IsBoxBdryPoint L p) (hq : IsBoxBdryPoint L q) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ (γ₁ γ₂ : R3 → ℝ)
      (h₁ : AprioriClass X L c_min C_max M₁ M α S_H γ₁)
      (h₂ : AprioriClass X L c_min C_max M₁ M α S_H γ₂) (ε : ℝ), 0 < ε → ε < ε₀ →
      LocalDtNClose hL hc_min (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) (ball p s) (ball q s) ε →
      Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤
        K * Real.log (1 / ε) ^ (-(2 * α / (2 * α + 3))) :=
  any_face_patch_log_stability_3D hX hR hXsub hRL hL hc_min hc_le hM₁ hM hα hSH isOpen_ball
    isOpen_ball ⟨p, mem_ball_self hs, hp⟩ ⟨q, mem_ball_self hs, hq⟩

/-- **Uniqueness as the limit `ε → 0`** (a consistency check on the constants). -/
theorem any_face_patch_uniqueness_3D {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) (hM₁ : 0 ≤ M₁)
    (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) {V_D V_N : Set R3} (hVD : IsOpen V_D)
    (hVN : IsOpen V_N) (hD : ∃ p ∈ V_D, IsBoxBdryPoint L p)
    (hN : ∃ p ∈ V_N, IsBoxBdryPoint L p) {γ₁ γ₂ : R3 → ℝ}
    (h₁ : AprioriClass X L c_min C_max M₁ M α S_H γ₁)
    (h₂ : AprioriClass X L c_min C_max M₁ M α S_H γ₂)
    (hdata : LocalDtNClose hL hc_min (continuous_isoMat3 h₁.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₁.bnd) (continuous_isoMat3 h₂.contDiff.continuous)
        (isAnisoElliptic_isoMat3 h₂.bnd) V_D V_N 0) :
    Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) = 0 := by
  obtain ⟨K, ε₀, hK, hε₀, -, H⟩ := any_face_patch_log_stability_3D hX hR hXsub hRL hL hc_min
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

/-- **The patches can really be on different faces**: for every `s ≤ L/4`, the balls of radius
`s` around the centres of the faces `{x₀ = L/2}` and `{x₁ = -L/2}` are disjoint, and both centres
are boundary points. -/
theorem adjacent_face_discs_witness {L s : ℝ} (hL : 0 < L) (hs : s ≤ L / 4) :
    IsBoxBdryPoint L (WithLp.toLp 2 ![L / 2, 0, 0]) ∧
    IsBoxBdryPoint L (WithLp.toLp 2 ![0, -(L / 2), 0]) ∧
    Disjoint (ball (WithLp.toLp 2 ![L / 2, 0, 0] : R3) s)
      (ball (WithLp.toLp 2 ![0, -(L / 2), 0] : R3) s) := by
  have hL2 : 0 < L / 2 := by linarith
  refine ⟨⟨fun k => ?_, 0, ?_⟩, ⟨fun k => ?_, 1, ?_⟩, ball_disjoint_ball ?_⟩
  · fin_cases k <;> simp [abs_of_pos hL2, hL2.le]
  · simp [abs_of_pos hL2]
  · fin_cases k <;> simp [abs_of_pos hL2, hL2.le]
  · simp [abs_of_pos hL2]
  · have h1 := PiLp.norm_apply_le ((WithLp.toLp 2 ![L / 2, 0, 0] : R3) -
      (WithLp.toLp 2 ![0, -(L / 2), 0] : R3)) 0
    rw [dist_eq_norm]
    have h2 : ‖((WithLp.toLp 2 ![L / 2, 0, 0] : R3) -
        (WithLp.toLp 2 ![0, -(L / 2), 0] : R3)) 0‖ = L / 2 := by
      simp [hL.le]
    linarith

end MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D
