/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
import MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D
import MathlibExt.Analysis.Scattering.AdjacentFaceLogStability3D
import MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D
import MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D
import MathlibExt.Analysis.Scattering.SeparatePatchLogLogExample3D

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace AdjacentFaceCalderonObstruction3DChallenge
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace FourierTransform

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)
def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0

def closedBox (L : ℝ) : Set R3 := {x : R3 | ∀ i : Fin 3, |x i| ≤ L / 2}
def supNorm3 (x : R3) : ℝ := max |x 0| (max |x 1| |x 2|)
def IsBoxBdryPoint (L : ℝ) (x : R3) : Prop :=
  (∀ i : Fin 3, |x i| ≤ L / 2) ∧ ∃ i : Fin 3, |x i| = L / 2
def VanishesOffPatch (L : ℝ) (V : Set R3) (g : R3 → ℝ) : Prop :=
  ∀ x : R3, (∀ i, |x i| ≤ L / 2) → (∃ i, |x i| = L / 2) → x ∉ V → g x = 0
noncomputable def isoMat3 (γ : R3 → ℝ) : AnisoMatR 3 := fun x => γ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)

noncomputable def h1BoxNormSmooth (L : ℝ) (g : R3 → ℝ) : ℝ :=
  Real.sqrt ((∫ x in boxSetND b3 L, (g x) ^ 2) +
    (∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec g x i) ^ 2))

def HasLocalWeakH1DtNClose (L : ℝ) (A₁ A₂ : AnisoMatR 3) (V_D V_N : Set R3) (ε : ℝ) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h →
    VanishesOffPatch L V_D g → VanishesOffPatch L V_N h →
    ∀ G H U₁ U₂ : H1Ambient L, IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1AnisoHarmonic L A₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1AnisoHarmonic L A₂ U₂ → U₂ - G ∈ H10Box3 L →
      |h1AnisoBilin L A₁ U₁ H - h1AnisoBilin L A₂ U₂ H| ≤
        ε * h1BoxNormSmooth L g * h1BoxNormSmooth L h

def HasHolderGrad (L Λ M β : ℝ) (γ : R3 → ℝ) : Prop :=
  ContDiff ℝ 1 γ ∧ (∀ x ∈ closedBox L, ‖fderiv ℝ γ x‖ ≤ Λ) ∧
  (∀ x ∈ closedBox L, ∀ y ∈ closedBox L, ‖fderiv ℝ γ x - fderiv ℝ γ y‖ ≤ M * ‖x - y‖ ^ β)
def AffineLayerClass (L R c C Λ M β : ℝ) (γ : R3 → ℝ) : Prop :=
  ContDiff ℝ 2 γ ∧ (∀ x, c ≤ γ x ∧ γ x ≤ C) ∧ HasHolderGrad L Λ M β γ ∧
  ∃ a : ℝ, ∃ l : Fin 3 → ℝ, ∀ x ∈ closedBox L, R < ‖x‖ →
    Real.sqrt (γ x) = a + ∑ j : Fin 3, l j * x j
noncomputable def realCondSqrt (γ : R3 → ℝ) (x : R3) : ℂ := ((Real.sqrt (γ x) : ℝ) : ℂ)
noncomputable def liouvillePotentialReal (γ : R3 → ℝ) (x : R3) : ℂ :=
  Laplacian.laplacian (realCondSqrt γ) x / realCondSqrt γ x
def AffineAprioriClass (L R c C Λ M β N α S_H : ℝ) (γ : R3 → ℝ) : Prop :=
  AffineLayerClass L R c C Λ M β γ ∧
  (∀ x ∈ closedBall (0 : R3) R, ‖liouvillePotentialReal γ x‖ ≤ N) ∧
  Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
    ‖𝓕 ((closedBall (0 : R3) R).indicator (liouvillePotentialReal γ)) ζ‖ ^ 2) volume ∧
  ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
    ‖𝓕 ((closedBall (0 : R3) R).indicator (liouvillePotentialReal γ)) ζ‖ ^ 2 ≤ S_H ^ 2
def AffineLayer (L σ m A : ℝ) (γ s : R3 → ℝ) (a : ℝ) (l : Fin 3 → ℝ) : Prop :=
  ContDiff ℝ 2 s ∧ (∀ x, γ x = s x ^ 2) ∧ (∀ x, m ≤ s x ∧ s x ≤ A) ∧
  (∀ x, σ ≤ supNorm3 x → supNorm3 x ≤ L / 2 → s x = a + ∑ j : Fin 3, l j * x j) ∧
  (∀ x, σ ≤ supNorm3 x → supNorm3 x < L / 2 → ∀ j : Fin 3, gradVec s x j = l j) ∧
  (∀ j : Fin 3, |l j| ≤ A)

def edgePt (L z : ℝ) : R3 := WithLp.toLp 2 ![L / 2, L / 2, z]
def centrePatch (L : ℝ) (j : Fin 3) : Set R3 := ball (EuclideanSpace.single j (L / 2)) (L / 4)
def pD (L : ℝ) : R3 := WithLp.toLp 2 ![L / 2, L / 4, 0]
def pN (L : ℝ) : R3 := WithLp.toLp 2 ![L / 2, -L / 4, 0]
def qP (L : ℝ) : R3 := WithLp.toLp 2 ![L / 2, 0, 0]
def qN1 (L : ℝ) : R3 := WithLp.toLp 2 ![0, L / 2, 0]
def qM (L : ℝ) : R3 := WithLp.toLp 2 ![-L / 2, 0, 0]
def DataDetermine (L : ℝ) (V_D V_N : Set R3) : Prop :=
  ∀ γ₁ γ₂ : R3 → ℝ, Continuous γ₁ → Continuous γ₂ →
    (∀ x, 1 / 16 ≤ γ₁ x ∧ γ₁ x ≤ 9) → (∀ x, 1 / 16 ≤ γ₂ x ∧ γ₂ x ≤ 9) →
    HasLocalWeakH1DtNClose L (isoMat3 γ₁) (isoMat3 γ₂) V_D V_N 0 →
    ∀ x ∈ closedBox L, γ₁ x = γ₂ x

section H1Bridge

private lemma inner_vec_ibpTestVec (v : EuclideanSpace ℝ (Fin 4))
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ) (j : Fin 3)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    ⟪v, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec φ j x⟫ =
      v 0 * MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
      v j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

private lemma inner_ibpTestLp_eq (L : ℝ)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ)
    (hφ : ContDiff ℝ 2 φ) (j : Fin 3) :
    ⟪U, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp L φ
          (hφ.of_le (by norm_num)) j⟫ =
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 *
            MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x)
        ∂(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_ibpTestVec
      (hφ.of_le (by norm_num)) j)).coeFn_toLp] with x hx
  dsimp only [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp]
  rw [hx, inner_vec_ibpTestVec]

private lemma mem_H1Box3_iff (L : ℝ) (U : H1Ambient L) :
    U ∈ H1Box3 L ↔ U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  constructor
  · intro hU φ hφ hb j; exact (inner_ibpTestLp_eq L U' φ hφ j).trans (hU φ hφ hb j)
  · intro hU φ hφ hb j; exact (inner_ibpTestLp_eq L U' φ hφ j).symm.trans (hU φ hφ hb j)

private lemma isH1Jet_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    IsH1Jet L u (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_jet4 hu)).coeFn_toLp

private lemma eq_embH1_of_isH1Jet {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    {U : H1Ambient L} (hU : IsH1Jet L u U) :
    U = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  Lp.ext (hU.trans (isH1Jet_embH1 hL hu).symm)

private lemma mem_closure_ext_h10Pre_iff {L : ℝ} (hL : 0 < L)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L) :
    U ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  have hcl : closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) =
      Subtype.val '' closure (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    apply Set.Subset.antisymm
    · have hclosed_img : IsClosed (Subtype.val '' closure
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) := by
        obtain ⟨t, ht_closed, ht_eq⟩ := isClosed_induced_iff.mp
          (isClosed_closure (s := (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))))
        have himg_eq : Subtype.val '' closure
            (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) =
            t ∩ (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)) := by
          rw [← ht_eq]; ext x; constructor
          · rintro ⟨⟨y, hy⟩, hyt, rfl⟩; exact ⟨hyt, hy⟩
          · rintro ⟨hxt, hx⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
        rw [himg_eq]
        exact ht_closed.inter (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isClosed_H1Box3 L)
      exact hclosed_img.closure_subset_iff.mpr (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image continuous_subtype_val
  rw [hcl]; constructor
  · rintro ⟨⟨V, hV⟩, hmem, rfl⟩; exact ⟨hV, hmem⟩
  · rintro ⟨hU, hmem⟩; exact ⟨⟨U, hU⟩, hmem, rfl⟩

private lemma mem_H10Box3_iff {L : ℝ} (hL : 0 < L) (U : H1Ambient L) :
    U ∈ H10Box3 L ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  have hset : ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    ext V; constructor
    · rintro ⟨e, he, hb, hjet⟩
      refine ⟨MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL e (he.of_le (by norm_num)),
        ⟨e, he, hb, rfl⟩, (eq_embH1_of_isH1Jet hL (he.of_le (by norm_num)) hjet).symm⟩
    · rintro ⟨W, ⟨e, he, hb, rfl⟩, rfl⟩
      exact ⟨e, he, hb, isH1Jet_embH1 hL (he.of_le (by norm_num))⟩
  have hcl_eq : closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) :=
    congrArg closure hset
  have hiff : U' ∈ closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) ↔
      ∃ hU : U' ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U', hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
    rw [hcl_eq]; exact mem_closure_ext_h10Pre_iff hL U'
  exact hiff

private lemma isWeakH1AnisoHarmonic_iff {L : ℝ} (hL : 0 < L) (A : AnisoMatR 3) (U : H1Ambient L) :
    IsWeakH1AnisoHarmonic L A U ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        ∀ e ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL,
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1AnisoBilin L A ⟨U, hU⟩ e = 0 := by
  constructor
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mp hU, fun e he => hharm e.1 ((mem_H10Box3_iff hL e.1).mpr ⟨e.2, he⟩)⟩
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mpr hU, fun E hE => ?_⟩
    obtain ⟨hE1, hE0⟩ := (mem_H10Box3_iff hL E).mp hE
    exact hharm ⟨E, hE1⟩ hE0

private lemma boxNorm_embH1_eq {L : ℝ} (hL : 0 < L) {g : R3 → ℝ} (hg : ContDiff ℝ 1 g) :
    MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.boxNorm L
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g hg) =
      h1BoxNormSmooth L g := by
  rw [MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.boxNorm,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValNormSq_embH1,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradNormSq_embH1,
    h1BoxNormSmooth]
  rfl

private lemma localDtNClose_iff {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hE₁ : MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.IsAnisoElliptic c_min C_max A₁)
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₂ : MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.IsAnisoElliptic c_min C_max A₂)
    (V_D V_N : Set R3) (ε : ℝ) :
    HasLocalWeakH1DtNClose L A₁ A₂ V_D V_N ε ↔
      MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.LocalDtNClose
        hL hc_min hA₁ hE₁ hA₂ hE₂ V_D V_N ε := by
  constructor
  · intro h g h' hg hh hgD hhN
    have hg1 := MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.contDiff_one_of_top hg
    have hh1 := MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.contDiff_one_of_top hh
    let G := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g hg1
    let H := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h' hh1
    let U₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA₁ hE₁ G
    let U₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA₂ hE₂ G
    have hbd := h g h' hg hh hgD hhN G.1 H.1 U₁.1 U₂.1
      (isH1Jet_embH1 hL hg1) (isH1Jet_embH1 hL hh1)
      ((isWeakH1AnisoHarmonic_iff hL A₁ U₁.1).mpr ⟨U₁.2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hA₁ hE₁ G⟩)
      ((mem_H10Box3_iff hL (U₁.1 - G.1)).mpr ⟨(U₁ - G).2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hA₁ hE₁ G⟩)
      ((isWeakH1AnisoHarmonic_iff hL A₂ U₂.1).mpr ⟨U₂.2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hA₂ hE₂ G⟩)
      ((mem_H10Box3_iff hL (U₂.1 - G.1)).mpr ⟨(U₂ - G).2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hA₂ hE₂ G⟩)
    rw [boxNorm_embH1_eq hL hg1, boxNorm_embH1_eq hL hh1]
    exact hbd
  · intro h0 g h' hg hh hgD hhN G H U₁ U₂ hG hH hU₁ hsub₁ hU₂ hsub₂
    have hg1 := MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.contDiff_one_of_top hg
    have hh1 := MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D.contDiff_one_of_top hh
    have hGe := eq_embH1_of_isH1Jet hL hg1 hG
    have hHe := eq_embH1_of_isH1Jet hL hh1 hH
    let G0 := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g hg1
    let H0 := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h' hh1
    obtain ⟨hU1m, hU1h⟩ := (isWeakH1AnisoHarmonic_iff hL A₁ U₁).mp hU₁
    obtain ⟨hU2m, hU2h⟩ := (isWeakH1AnisoHarmonic_iff hL A₂ U₂).mp hU₂
    obtain ⟨hsub1_h1, hsub1m⟩ := (mem_H10Box3_iff hL (U₁ - G)).mp hsub₁
    obtain ⟨hsub2_h1, hsub2m⟩ := (mem_H10Box3_iff hL (U₂ - G)).mp hsub₂
    let G0v : H1Ambient L := G0.1
    have hsub1m' : (⟨U₁, hU1m⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) - G0 ∈
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
      have heq : (⟨U₁, hU1m⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) - G0 =
          ⟨U₁ - G, hsub1_h1⟩ :=
        Subtype.ext (show U₁ - G0v = U₁ - G from congrArg (U₁ - ·) hGe.symm)
      rw [heq]; exact hsub1m
    have hsub2m' : (⟨U₂, hU2m⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) - G0 ∈
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
      have heq : (⟨U₂, hU2m⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) - G0 =
          ⟨U₂ - G, hsub2_h1⟩ :=
        Subtype.ext (show U₂ - G0v = U₂ - G from congrArg (U₂ - ·) hGe.symm)
      rw [heq]; exact hsub2m
    have hU1eq : (⟨U₁, hU1m⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) =
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA₁ hE₁ G0 :=
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.exists_unique_weakAnisoDirichletLift
        hL hc_min hA₁ hE₁ G0).choose_spec.2 ⟨U₁, hU1m⟩ ⟨hsub1m', hU1h⟩
    have hU2eq : (⟨U₂, hU2m⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) =
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA₂ hE₂ G0 :=
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.exists_unique_weakAnisoDirichletLift
        hL hc_min hA₂ hE₂ G0).choose_spec.2 ⟨U₂, hU2m⟩ ⟨hsub2m', hU2h⟩
    have hpair := h0 g h' hg hh hgD hhN
    rw [boxNorm_embH1_eq hL hg1, boxNorm_embH1_eq hL hh1] at hpair
    have hU1val : U₁ = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA₁ hE₁ G0).1 :=
      congrArg Subtype.val hU1eq
    have hU2val : U₂ = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA₂ hE₂ G0).1 :=
      congrArg Subtype.val hU2eq
    rw [hU1val, hU2val, hHe]
    exact hpair

private lemma liouvillePotentialReal_eq (γ : R3 → ℝ) :
    liouvillePotentialReal γ =
      MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT.liouvillePotentialReal γ := by
  funext x; rfl

private lemma edgePt_eq (L z : ℝ) :
    edgePt L z = MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.edgePt L z := by
  ext i
  fin_cases i <;> simp [edgePt,
    MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D.edgePt,
    MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D.facePt]

private lemma qP_eq (L : ℝ) :
    qP L = MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.qP L := by
  ext i
  fin_cases i <;> simp [qP, MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.qP]

private lemma qM_eq (L : ℝ) :
    qM L = MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.qM L := by
  ext i
  fin_cases i <;> simp [qM, MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.qM, neg_div]

private lemma toExtAffineLayerClass {L R c C Λ M β : ℝ} {γ : R3 → ℝ}
    (h : AffineLayerClass L R c C Λ M β γ) :
    MathlibExt.Analysis.Scattering.AffineLayerFullData3D.AffineLayerClass L R c C Λ M β γ :=
  ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2.1, h.2.2.1.2.2⟩, h.2.2.2⟩

private lemma fromExtAffineLayerClass {L R c C Λ M β : ℝ} {γ : R3 → ℝ}
    (h : MathlibExt.Analysis.Scattering.AffineLayerFullData3D.AffineLayerClass L R c C Λ M β γ) :
    AffineLayerClass L R c C Λ M β γ :=
  ⟨h.contDiff, h.bnd, ⟨h.grad.contDiff, h.grad.grad, h.grad.holder⟩, h.layer⟩

private lemma toExtAffineAprioriClass {L R c C Λ M β N α S_H : ℝ} {γ : R3 → ℝ}
    (h : AffineAprioriClass L R c C Λ M β N α S_H γ) :
    MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.AffineAprioriClass L R c C Λ M β N α S_H γ :=
  ⟨toExtAffineLayerClass h.1,
    by rw [← liouvillePotentialReal_eq γ]; exact h.2.1,
    by rw [← liouvillePotentialReal_eq γ]; exact h.2.2.1,
    by rw [← liouvillePotentialReal_eq γ]; exact h.2.2.2⟩

private lemma fromExtAffineAprioriClass {L R c C Λ M β N α S_H : ℝ} {γ : R3 → ℝ}
    (h : MathlibExt.Analysis.Scattering.AffineLayerLogStability3D.AffineAprioriClass L R c C Λ M β N α S_H γ) :
    AffineAprioriClass L R c C Λ M β N α S_H γ :=
  ⟨fromExtAffineLayerClass h.toAffineLayerClass,
    by rw [liouvillePotentialReal_eq γ]; exact h.pot,
    by rw [liouvillePotentialReal_eq γ]; exact h.sob_int,
    by rw [liouvillePotentialReal_eq γ]; exact h.sob_le⟩

private lemma toExtAffineLayer {L σ m A a : ℝ} {l : Fin 3 → ℝ} {γ s : R3 → ℝ}
    (h : AffineLayer L σ m A γ s a l) :
    MathlibExt.Analysis.Scattering.AffineLayerFullData3D.AffineLayer L σ m A γ s a l :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

private lemma dataDetermine_iff {L : ℝ} (hL : 0 < L) (V_D V_N : Set R3) :
    DataDetermine L V_D V_N ↔
      MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.DataDetermine L hL V_D V_N := by
  constructor
  · intro H γ₁ γ₂ h₁ h₂ b₁ b₂ hloc
    exact H γ₁ γ₂ h₁ h₂ b₁ b₂ ((localDtNClose_iff hL (by norm_num : (0 : ℝ) < 1 / 16)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 h₁)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 b₁)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 h₂)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 b₂)
      V_D V_N 0).mpr hloc)
  · intro H γ₁ γ₂ h₁ h₂ b₁ b₂ hloc
    exact H γ₁ γ₂ h₁ h₂ b₁ b₂ ((localDtNClose_iff hL (by norm_num : (0 : ℝ) < 1 / 16)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 h₁)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 b₁)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 h₂)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 b₂)
      V_D V_N 0).mp hloc)

end H1Bridge

theorem adjacent_face_calderon_unique_anywhere_3d {L R c C Λ M β N α S_H : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc : 0 < c) (hcC : c ≤ C) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hN0 : 0 ≤ N) (hα : 0 < α)
    {V_D V_N : Set R3} (hVD : IsOpen V_D) (hVN : IsOpen V_N)
    (hDface : ∀ x ∈ V_D, IsBoxBdryPoint L x → x 1 = L / 2 ∧ |x 0| < L / 2 ∧ |x 2| < L / 2)
    (hNface : ∀ x ∈ V_N, IsBoxBdryPoint L x → x 0 = L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2)
    (hD : ∃ q ∈ V_D, IsBoxBdryPoint L q) (hN : ∃ p ∈ V_N, IsBoxBdryPoint L p)
    {γ₁ γ₂ : R3 → ℝ} (hc₁ : AffineAprioriClass L R c C Λ M β N α S_H γ₁)
    (hc₂ : AffineAprioriClass L R c C Λ M β N α S_H γ₂)
    (hdata : HasLocalWeakH1DtNClose L (isoMat3 γ₁) (isoMat3 γ₂) V_D V_N 0) :
    ∀ x ∈ closedBox L, γ₁ x = γ₂ x :=
  MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D.adjacent_face_calderon_unique_anywhere
    hL hRL hc hcC hΛ hM hβ hβ1 hN0 hα hVD hVN hDface hNface hD hN
    (toExtAffineAprioriClass hc₁) (toExtAffineAprioriClass hc₂)
    ((localDtNClose_iff hL hc
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hc₁.1.1.continuous)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hc₁.1.2.1)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hc₂.1.1.continuous)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hc₂.1.2.1)
      V_D V_N 0).mp hdata)

theorem adjacent_face_calderon_unique_anywhere_nonvacuous_3d {L R : ℝ} (hL : 0 < L) (hRL : 2 * R < L) :
    ∃ γ : R3 → ℝ, AffineAprioriClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 0 1 0 γ ∧
      (∃ x ∈ closedBox L, ∃ y ∈ closedBox L, γ x ≠ γ y) ∧
      IsOpen (centrePatch L 1) ∧ IsOpen (centrePatch L 0) ∧
      Disjoint (centrePatch L 1) (centrePatch L 0) ∧
      (∀ x ∈ centrePatch L 1, |x 0| < L / 4) ∧ (∀ x ∈ centrePatch L 0, |x 1| < L / 4) ∧
      (∀ x ∈ centrePatch L 1, IsBoxBdryPoint L x → x 1 = L / 2 ∧ |x 0| < L / 2 ∧ |x 2| < L / 2) ∧
      (∀ x ∈ centrePatch L 0, IsBoxBdryPoint L x → x 0 = L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) ∧
      (∃ q ∈ centrePatch L 1, IsBoxBdryPoint L q) ∧ (∃ p ∈ centrePatch L 0, IsBoxBdryPoint L p) ∧
      HasLocalWeakH1DtNClose L (isoMat3 γ) (isoMat3 γ) (centrePatch L 1) (centrePatch L 0) 0 := by
  obtain ⟨γ, hγ, hnc, ho1, ho2, hdisj, ha1, ha2, hf1, hf2, hb1, hb2, hloc⟩ :=
    MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D.adjacent_face_calderon_unique_anywhere_nonvacuous hL hRL
  exact ⟨γ, fromExtAffineAprioriClass hγ, hnc, ho1, ho2, hdisj, ha1, ha2, hf1, hf2, hb1, hb2,
    (localDtNClose_iff hL (pow_pos hL 2)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ.contDiff.continuous)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hγ.bnd)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ.contDiff.continuous)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hγ.bnd)
      _ _ 0).mpr (hloc hγ)⟩

theorem adjacent_face_calderon_log_stability_3d {L R c C Λ M β N α S_H z r : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc : 0 < c) (hcC : c ≤ C) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hN0 : 0 ≤ N) (hα : 0 < α) (hz : |z| < L / 2) (hr : 0 < r)
    {V_D V_N : Set R3} (hVD : IsOpen V_D) (hVN : IsOpen V_N)
    (hD : ∀ x, IsBoxBdryPoint L x → x 1 = L / 2 → x 0 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_D)
    (hN : ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → x 1 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_N) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ∀ (γ₁ γ₂ : R3 → ℝ),
      AffineAprioriClass L R c C Λ M β N α S_H γ₁ →
      AffineAprioriClass L R c C Λ M β N α S_H γ₂ →
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      HasLocalWeakH1DtNClose L (isoMat3 γ₁) (isoMat3 γ₂) V_D V_N ε →
      ∀ x ∈ closedBox L,
        |γ₁ x - γ₂ x| ≤ K * Real.log (1 / ε) ^ (-(2 / 5 * (2 * α / (2 * α + 3)))) := by
  obtain ⟨K, ε₀, hK, hε₀, hmain⟩ :=
    MathlibExt.Analysis.Scattering.AdjacentFaceLogStability3D.adjacent_face_calderon_log_stability
      hL hRL hc hcC hΛ hM hβ hβ1 hN0 hα hz hr hVD hVN
      (fun x hb hx1 hx0 hdist => hD x hb hx1 hx0 (by rw [edgePt_eq L z]; exact hdist))
      (fun x hb hx0 hx1 hdist => hN x hb hx0 hx1 (by rw [edgePt_eq L z]; exact hdist))
  refine ⟨K, ε₀, hK, hε₀, fun γ₁ γ₂ hc₁ hc₂ ε hε hεlt hdata => ?_⟩
  exact hmain γ₁ γ₂ (toExtAffineAprioriClass hc₁) (toExtAffineAprioriClass hc₂) ε hε hεlt
    ((localDtNClose_iff hL hc
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hc₁.1.1.continuous)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hc₁.1.2.1)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hc₂.1.1.continuous)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hc₂.1.2.1)
      V_D V_N ε).mp hdata)

theorem adjacent_face_calderon_log_stability_nonvacuous_3d {L R : ℝ} (hL : 0 < L) (hRL : 2 * R < L) :
    ∃ γ : R3 → ℝ, AffineAprioriClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 0 1 0 γ ∧
      (∃ x ∈ closedBox L, ∃ y ∈ closedBox L, γ x ≠ γ y) ∧
      IsOpen {x : R3 | x 0 < x 1} ∧ IsOpen {x : R3 | x 1 < x 0} ∧
      Disjoint {x : R3 | x 0 < x 1} {x : R3 | x 1 < x 0} ∧
      (∀ z r : ℝ, ∀ x, IsBoxBdryPoint L x → x 1 = L / 2 → x 0 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ {x : R3 | x 0 < x 1}) ∧
      (∀ z r : ℝ, ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → x 1 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ {x : R3 | x 1 < x 0}) ∧
      ∀ ε : ℝ, 0 ≤ ε → HasLocalWeakH1DtNClose L (isoMat3 γ) (isoMat3 γ) {x : R3 | x 0 < x 1} {x : R3 | x 1 < x 0} ε := by
  obtain ⟨γ, hγ, hnc, ho1, ho2, hdisj, h1, h2, hloc⟩ :=
    MathlibExt.Analysis.Scattering.AdjacentFaceLogStability3D.adjacent_face_calderon_log_stability_nonvacuous hL hRL
  exact ⟨γ, fromExtAffineAprioriClass hγ, hnc, ho1, ho2, hdisj,
    (fun z r x hb hx1 hx0 hdist => h1 z r x hb hx1 hx0 (by rw [← edgePt_eq L z]; exact hdist)),
    (fun z r x hb hx0 hx1 hdist => h2 z r x hb hx0 hx1 (by rw [← edgePt_eq L z]; exact hdist)),
    fun ε hε =>
      (localDtNClose_iff hL (pow_pos hL 2)
        (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ.contDiff.continuous)
        (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hγ.bnd)
        (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ.contDiff.continuous)
        (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hγ.bnd)
        _ _ ε).mpr (hloc hγ ε hε)⟩

theorem pairing_eq_of_harmonic_gauge_3d {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {c γ : R3 → ℝ} (hc : ContDiff ℝ 3 c) (hne : ∀ x, c x ≠ 0) (hsq : ∀ x, γ x = c x ^ 2)
    (hharm : ∀ x ∈ boxSetND b3 L, Laplacian.laplacian c x = 0) (hγ : Continuous γ)
    (hb : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) (hb₁ : ∀ _ : R3, c_min ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ C_max)
    {V_D V_N : Set R3} (hDN : Disjoint V_D V_N)
    (hD : ∀ x ∈ V_D, IsBoxBdryPoint L x → c x = 1) (hN : ∀ x ∈ V_N, IsBoxBdryPoint L x → c x = 1) :
    HasLocalWeakH1DtNClose L (isoMat3 γ) (isoMat3 fun _ => 1) V_D V_N 0 := by
  have h1c : Continuous (fun _ : R3 => (1 : ℝ)) := continuous_const
  exact (localDtNClose_iff hL hc_min
    (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ)
    (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hb)
    (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 h1c)
    (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hb₁)
    V_D V_N 0).mpr
    (MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.localDtNClose_zero_of_harmonic_gauge
      hL hc_min hc hne hsq hharm hγ hb hb₁ hDN hD hN)

theorem disjoint_patch_not_unique_any_placement_3d {L : ℝ} (hL : 0 < L) :
    (∃ γ : R3 → ℝ, Continuous γ ∧ (∀ x, 1 / 16 ≤ γ x ∧ γ x ≤ 9) ∧
      (∀ x ∈ closedBox L, Real.sqrt (γ x) = 1 + (1 / (4 * L ^ 2)) * ((x 0 - L / 2) * (x 1 - L / 2))) ∧
      γ 0 ≠ 1 ∧
      (∀ V_D V_N : Set R3, Disjoint V_D V_N →
        (∀ x ∈ V_D, IsBoxBdryPoint L x → x 0 = L / 2 ∨ x 1 = L / 2) →
        (∀ x ∈ V_N, IsBoxBdryPoint L x → x 0 = L / 2 ∨ x 1 = L / 2) →
        HasLocalWeakH1DtNClose L (isoMat3 γ) (isoMat3 fun _ => 1) V_D V_N 0) ∧
      (∀ σ m A a : ℝ, ∀ l : Fin 3 → ℝ, ∀ s : R3 → ℝ, σ ≤ L / 2 → 0 < m → ¬ AffineLayer L σ m A γ s a l)) ∧
    ¬ DataDetermine L (ball (pD L) (L / 8)) (ball (pN L) (L / 8)) ∧
    ¬ DataDetermine L (ball (qP L) (L / 8)) (ball (qN1 L) (L / 8)) ∧
    ¬ ∀ (γ₁ γ₂ : R3 → ℝ),
      AffineLayerClass L (-1) (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 γ₁ →
      AffineLayerClass L (-1) (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 γ₂ →
      HasLocalWeakH1DtNClose L (isoMat3 γ₁) (isoMat3 γ₂) (ball (qP L) (L / 8)) (ball (qM L) (L / 8)) 0 →
      ∀ x ∈ closedBox L, γ₁ x = γ₂ x := by
  obtain ⟨hsq, hne, hpair⟩ :=
    MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.adjacent_face_harmonic_witness hL
  obtain ⟨hsame, hadj, hopp⟩ :=
    MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.disjoint_patch_not_unique_any_placement hL
  refine ⟨⟨MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.γW L,
      MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.continuous_γW L,
      MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.γW_bnd L,
      hsq, hne, fun V_D V_N hDN hD hN => ?_, fun σ m A a l s hσ hm hal => ?_⟩,
    ?_, ?_, ?_⟩
  · exact (localDtNClose_iff hL (by norm_num : (0 : ℝ) < 1 / 16)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3
        (MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.continuous_γW L))
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3
        (MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.γW_bnd L))
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 continuous_const)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3
        MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.one_bnd)
      V_D V_N 0).mpr (hpair V_D V_N hDN hD hN)
  · exact MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.witness_not_affineLayer
      hL hσ hm (toExtAffineLayer hal)
  · intro h; exact hsame ((dataDetermine_iff hL _ _).mp h)
  · intro h; exact hadj ((dataDetermine_iff hL _ _).mp h)
  · intro H
    exact hopp fun γ₁ γ₂ hc₁ hc₂ hloc =>
      H γ₁ γ₂ (fromExtAffineLayerClass hc₁) (fromExtAffineLayerClass hc₂)
        ((localDtNClose_iff hL (pow_pos hL 2)
          (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hc₁.contDiff.continuous)
          (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hc₁.bnd)
          (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hc₂.contDiff.continuous)
          (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hc₂.bnd)
          _ _ 0).mpr (by rw [qP_eq L, qM_eq L]; exact hloc))

theorem adjacent_face_calderon_loglog_stability_anywhere_3d {L R c C Λ M β N α S_H : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc : 0 < c) (hcC : c ≤ C) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hN0 : 0 ≤ N) (hα : 0 < α)
    {V_D V_N : Set R3} (hVD : IsOpen V_D) (hVN : IsOpen V_N)
    (hDface : ∀ x ∈ V_D, IsBoxBdryPoint L x → x 1 = L / 2 ∧ |x 0| < L / 2 ∧ |x 2| < L / 2)
    (hNface : ∀ x ∈ V_N, IsBoxBdryPoint L x → x 0 = L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2)
    (hD : ∃ q ∈ V_D, IsBoxBdryPoint L q) (hN : ∃ p ∈ V_N, IsBoxBdryPoint L p) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ∀ (γ₁ γ₂ : R3 → ℝ),
      AffineAprioriClass L R c C Λ M β N α S_H γ₁ →
      AffineAprioriClass L R c C Λ M β N α S_H γ₂ →
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      HasLocalWeakH1DtNClose L (isoMat3 γ₁) (isoMat3 γ₂) V_D V_N ε →
      ∀ x ∈ closedBox L,
        |γ₁ x - γ₂ x| ≤ K * Real.log (Real.log (1 / ε)) ^ (-(2 / 5 * (2 * α / (2 * α + 3)))) := by
  obtain ⟨K, ε₀, hK, hε₀, hmain⟩ :=
    MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.adjacent_face_calderon_loglog_stability_anywhere
      hL hRL hc hcC hΛ hM hβ hβ1 hN0 hα hVD hVN hDface hNface hD hN
  refine ⟨K, ε₀, hK, hε₀, fun γ₁ γ₂ hc₁ hc₂ ε hε hεlt hdata => ?_⟩
  exact hmain γ₁ γ₂ (toExtAffineAprioriClass hc₁) (toExtAffineAprioriClass hc₂) ε hε hεlt
    ((localDtNClose_iff hL hc
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hc₁.1.1.continuous)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hc₁.1.2.1)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hc₂.1.1.continuous)
      (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hc₂.1.2.1)
      V_D V_N ε).mp hdata)

theorem separate_patch_loglog_two_conductivities_3d {L R : ℝ} (hL : 0 < L) (hRL : 2 * R < L) :
    ∃ γ₁ γ₂ : R3 → ℝ,
      AffineAprioriClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 0 1 0 γ₁ ∧
      AffineAprioriClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 0 1 0 γ₂ ∧
      (∃ x ∈ closedBox L, γ₁ x ≠ γ₂ x) ∧
      Disjoint (centrePatch L 1) (centrePatch L 0) ∧
      (∀ x ∈ centrePatch L 1, |x 0| < L / 4) ∧ (∀ x ∈ centrePatch L 0, |x 1| < L / 4) ∧
      ∃ K ε₀ ε₁ : ℝ, 0 < K ∧ 0 < ε₀ ∧ 0 < ε₁ ∧
        (∀ ε : ℝ, 0 < ε → ε < ε₀ →
          HasLocalWeakH1DtNClose L (isoMat3 γ₁) (isoMat3 γ₂) (centrePatch L 1) (centrePatch L 0) ε →
          ∀ x ∈ closedBox L,
            |γ₁ x - γ₂ x| ≤ K * Real.log (Real.log (1 / ε)) ^ (-(2 / 5 * (2 * (1 : ℝ) / (2 * 1 + 3))))) ∧
        (∀ ε : ℝ, 0 < ε → ε < ε₁ →
          ¬ HasLocalWeakH1DtNClose L (isoMat3 γ₁) (isoMat3 γ₂) (centrePatch L 1) (centrePatch L 0) ε) := by
  obtain ⟨γ₁, γ₂, h₁, h₂, hne, hdisj, ha1, ha2, K, ε₀, ε₁, hK, hε₀, hε₁, hstab, hnot⟩ :=
    MathlibExt.Analysis.Scattering.SeparatePatchLogLogExample3D.separate_patch_loglog_two_conductivities hL hRL
  refine ⟨γ₁, γ₂, fromExtAffineAprioriClass h₁, fromExtAffineAprioriClass h₂, hne, hdisj, ha1, ha2,
    K, ε₀, ε₁, hK, hε₀, hε₁, fun ε hε hεlt hdata => ?_, fun ε hε hεlt hdata => ?_⟩
  · exact hstab ε hε hεlt
      ((localDtNClose_iff hL (pow_pos hL 2)
        (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 h₁.contDiff.continuous)
        (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 h₁.bnd)
        (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 h₂.contDiff.continuous)
        (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 h₂.bnd)
        _ _ ε).mp hdata)
  · exact hnot ε hε hεlt
      ((localDtNClose_iff hL (pow_pos hL 2)
        (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 h₁.contDiff.continuous)
        (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 h₁.bnd)
        (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 h₂.contDiff.continuous)
        (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 h₂.bnd)
        _ _ ε).mp hdata)

end AdjacentFaceCalderonObstruction3DChallenge
end
