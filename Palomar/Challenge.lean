/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Adjacent-Face 3D Calderón Uniqueness (Affine Layer) & Disjoint-Patch Harmonic-Gauge Obstruction
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace AdjacentFaceCalderonAndObstruction3DChallenge
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

noncomputable def isoMat3 (γ : R3 → ℝ) : AnisoMatR 3 := fun x => γ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)
def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) := boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
def closedBox (L : ℝ) : Set R3 := {x | ∀ k, |x k| ≤ L / 2}
def supNorm3 (x : R3) : ℝ := max |x 0| (max |x 1| |x 2|)
def IsBoxBdryPoint (L : ℝ) (p : R3) : Prop := (∀ k, |p k| ≤ L / 2) ∧ ∃ k, |p k| = L / 2
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0
def VanishesOffPatch (L : ℝ) (V : Set R3) (g : R3 → ℝ) : Prop :=
  ∀ x : R3, (∀ i, |x i| ≤ L / 2) → (∃ i, |x i| = L / 2) → x ∉ V → g x = 0
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
noncomputable def facePt (h : ℝ) (w : ℝ × ℝ) : R3 :=
  w.1 • EuclideanSpace.single 0 1 + h • EuclideanSpace.single 1 1 + w.2 • EuclideanSpace.single 2 1
noncomputable def edgePt (L z : ℝ) : R3 := facePt (L / 2) (L / 2, z)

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
  closure { U : H1Ambient L | ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }
noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)
def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0

/-- Exact equality of doubly local weak `H¹(Q_L)` DtN pairings for smooth inputs on `V_D` and outputs on `V_N`. -/
def HasEqualLocalWeakH1DtN (L : ℝ) (A₁ A₂ : AnisoMatR 3) (V_D V_N : Set R3) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h →
    VanishesOffPatch L V_D g → VanishesOffPatch L V_N h →
    ∀ (G H U₁ U₂ : H1Ambient L), IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1AnisoHarmonic L A₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1AnisoHarmonic L A₂ U₂ → U₂ - G ∈ H10Box3 L →
      h1AnisoBilin L A₁ U₁ H = h1AnisoBilin L A₂ U₂ H

noncomputable def liouvillePotentialReal (γ : R3 → ℝ) (x : R3) : ℂ :=
  Laplacian.laplacian (fun y => ((Real.sqrt (γ y) : ℝ) : ℂ)) x / ((Real.sqrt (γ x) : ℝ) : ℂ)

def HolderGradient (L Λ M β : ℝ) (γ : R3 → ℝ) : Prop :=
  ContDiff ℝ 1 γ ∧ (∀ x ∈ closedBox L, ‖fderiv ℝ γ x‖ ≤ Λ) ∧
    (∀ x ∈ closedBox L, ∀ z ∈ closedBox L, ‖fderiv ℝ γ x - fderiv ℝ γ z‖ ≤ M * ‖x - z‖ ^ β)

def AffineLayer (L σ m A : ℝ) (γ s : R3 → ℝ) (a : ℝ) (l : Fin 3 → ℝ) : Prop :=
  ContDiff ℝ 2 s ∧ (∀ x, γ x = s x ^ 2) ∧ (∀ x, m ≤ s x ∧ s x ≤ A) ∧
    (∀ x, σ ≤ supNorm3 x → supNorm3 x ≤ L / 2 → s x = a + ∑ j, l j * x j) ∧
    (∀ x, σ ≤ supNorm3 x → supNorm3 x < L / 2 → ∀ j, gradVec s x j = l j) ∧ (∀ j, |l j| ≤ A)

def AffineLayerClass (L R c C Λ M β : ℝ) (γ : R3 → ℝ) : Prop :=
  ContDiff ℝ 2 γ ∧ (∀ x, c ≤ γ x ∧ γ x ≤ C) ∧ HolderGradient L Λ M β γ ∧
    ∃ (a : ℝ) (l : Fin 3 → ℝ), ∀ x ∈ closedBox L, R < ‖x‖ → Real.sqrt (γ x) = a + ∑ j, l j * x j

def AffineAprioriClass (L R c C Λ M β N α S_H : ℝ) (γ : R3 → ℝ) : Prop :=
  AffineLayerClass L R c C Λ M β γ ∧
    (∀ x ∈ closedBall (0 : R3) R, ‖liouvillePotentialReal γ x‖ ≤ N) ∧
    Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
      ‖FourierTransform.fourier ((closedBall (0 : R3) R).indicator (liouvillePotentialReal γ)) ζ‖ ^ 2) volume ∧
    ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
      ‖FourierTransform.fourier ((closedBall (0 : R3) R).indicator (liouvillePotentialReal γ)) ζ‖ ^ 2 ≤ S_H ^ 2

def DataDetermine (L : ℝ) (V_D V_N : Set R3) : Prop :=
  ∀ (γ₁ γ₂ : R3 → ℝ), Continuous γ₁ → Continuous γ₂ →
    (∀ x, 1 / 16 ≤ γ₁ x ∧ γ₁ x ≤ 9) → (∀ x, 1 / 16 ≤ γ₂ x ∧ γ₂ x ≤ 9) →
    HasEqualLocalWeakH1DtN L (isoMat3 γ₁) (isoMat3 γ₂) V_D V_N → ∀ x ∈ closedBox L, γ₁ x = γ₂ x

def pD (L : ℝ) : R3 := WithLp.toLp 2 ![L / 2, L / 4, 0]
def pN (L : ℝ) : R3 := WithLp.toLp 2 ![L / 2, -(L / 4), 0]
def qP (L : ℝ) : R3 := WithLp.toLp 2 ![L / 2, 0, 0]
def qM (L : ℝ) : R3 := WithLp.toLp 2 ![-(L / 2), 0, 0]
def qN1 (L : ℝ) : R3 := WithLp.toLp 2 ![0, L / 2, 0]

/-- **Adjacent-Face 3D Calderón Uniqueness with Unknown Affine Boundary Layer:**
if `γ₁, γ₂ ∈ AffineAprioriClass L R c C Λ M β N α S_H` have equal doubly-local weak `H¹(Q_L)` DtN
pairings on open patches `V_D, V_N` containing radius-`r` half-discs on adjacent faces `x₁ = L/2` and
`x₀ = L/2` meeting at the cube edge point `(L/2, L/2, z)` (`|z| < L/2`), then `γ₁ = γ₂` on `closedBox L`. -/
theorem adjacent_face_calderon_unique_3d {L R c C Λ M β N α S_H z r : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc : 0 < c) (hcC : c ≤ C) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hN0 : 0 ≤ N) (hα : 0 < α) (hz : |z| < L / 2) (hr : 0 < r)
    {V_D V_N : Set R3} (hVD : IsOpen V_D) (hVN : IsOpen V_N)
    (hD : ∀ x, IsBoxBdryPoint L x → x 1 = L / 2 → x 0 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_D)
    (hN : ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → x 1 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ V_N)
    {γ₁ γ₂ : R3 → ℝ} (hc₁ : AffineAprioriClass L R c C Λ M β N α S_H γ₁)
    (hc₂ : AffineAprioriClass L R c C Λ M β N α S_H γ₂)
    (hdata : HasEqualLocalWeakH1DtN L (isoMat3 γ₁) (isoMat3 γ₂) V_D V_N) :
    ∀ x ∈ closedBox L, γ₁ x = γ₂ x := by
  sorry

/-- **Non-Vacuousness of Adjacent-Face 3D Calderón Uniqueness (Non-Constant Witness & Disjoint Open Patches).** -/
theorem adjacent_face_calderon_unique_nonvacuous_3d {L R : ℝ} (hL : 0 < L) (hRL : 2 * R < L) :
    ∃ γ : R3 → ℝ, AffineAprioriClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 0 1 0 γ ∧
      (∃ x ∈ closedBox L, ∃ y ∈ closedBox L, γ x ≠ γ y) ∧
      IsOpen {x : R3 | x 0 < x 1} ∧ IsOpen {x : R3 | x 1 < x 0} ∧
      Disjoint {x : R3 | x 0 < x 1} {x : R3 | x 1 < x 0} ∧
      (∀ z r : ℝ, ∀ x, IsBoxBdryPoint L x → x 1 = L / 2 → x 0 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ {x : R3 | x 0 < x 1}) ∧
      (∀ z r : ℝ, ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → x 1 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ {x : R3 | x 1 < x 0}) ∧
      HasEqualLocalWeakH1DtN L (isoMat3 γ) (isoMat3 γ) {x : R3 | x 0 < x 1} {x : R3 | x 1 < x 0} := by
  sorry

/-- **Harmonic-Gauge Disjoint-Patch Obstruction (Daudé–Kamran–Nicoleau 2019):**
if `c ∈ C³` is nowhere zero, harmonic on `Q_L`, and equals `1` on `∂Q_L ∩ (V_D ∪ V_N)` for disjoint
patches `V_D, V_N`, then `γ = c²` and `γ = 1` have identical doubly-local weak `H¹(Q_L)` DtN pairings. -/
theorem pairing_eq_of_harmonic_gauge_3d {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {c γ : R3 → ℝ} (hc : ContDiff ℝ 3 c) (hne : ∀ x, c x ≠ 0) (hsq : ∀ x, γ x = c x ^ 2)
    (hharm : ∀ x ∈ boxSetND b3 L, Laplacian.laplacian c x = 0) (hγ : Continuous γ)
    (hb : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) (hb₁ : ∀ _ : R3, c_min ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ C_max)
    {V_D V_N : Set R3} (hDN : Disjoint V_D V_N)
    (hD : ∀ x ∈ V_D, IsBoxBdryPoint L x → c x = 1) (hN : ∀ x ∈ V_N, IsBoxBdryPoint L x → c x = 1) :
    HasEqualLocalWeakH1DtN L (isoMat3 γ) (isoMat3 fun _ => 1) V_D V_N := by
  sorry

/-- **Sharpness / Complete Disjoint-Patch Non-Uniqueness (Same Face, Adjacent Faces & Opposite Faces):**
(1) there exists a smooth conductivity `γ` (`√γ = 1 + (x₀ - L/2)(x₁ - L/2)/(4L²)` on `closedBox L`, `γ(0) ≠ 1`)
matching `γ = 1` on EVERY disjoint pair of subsets of the adjacent faces `{x₀ = L/2} ∪ {x₁ = L/2}` while
breaking `AffineLayer` for EVERY `σ ≤ L/2`;
(2) without the affine-layer hypothesis, disjoint-patch uniqueness fails on the same face and on adjacent
faces, and EVEN inside `AffineLayerClass` it fails for opposite faces. -/
theorem disjoint_patch_not_unique_any_placement_3d {L : ℝ} (hL : 0 < L) :
    (∃ γ : R3 → ℝ, Continuous γ ∧ (∀ x, 1 / 16 ≤ γ x ∧ γ x ≤ 9) ∧
      (∀ x ∈ closedBox L, Real.sqrt (γ x) = 1 + (1 / (4 * L ^ 2)) * ((x 0 - L / 2) * (x 1 - L / 2))) ∧
      γ 0 ≠ 1 ∧
      (∀ V_D V_N : Set R3, Disjoint V_D V_N →
        (∀ x ∈ V_D, IsBoxBdryPoint L x → x 0 = L / 2 ∨ x 1 = L / 2) →
        (∀ x ∈ V_N, IsBoxBdryPoint L x → x 0 = L / 2 ∨ x 1 = L / 2) →
        HasEqualLocalWeakH1DtN L (isoMat3 γ) (isoMat3 fun _ => 1) V_D V_N) ∧
      (∀ σ m A a : ℝ, ∀ l : Fin 3 → ℝ, ∀ s : R3 → ℝ, σ ≤ L / 2 → 0 < m → ¬ AffineLayer L σ m A γ s a l)) ∧
    ¬ DataDetermine L (ball (pD L) (L / 8)) (ball (pN L) (L / 8)) ∧
    ¬ DataDetermine L (ball (qP L) (L / 8)) (ball (qN1 L) (L / 8)) ∧
    ¬ ∀ (γ₁ γ₂ : R3 → ℝ),
      AffineLayerClass L (-1) (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 γ₁ →
      AffineLayerClass L (-1) (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 γ₂ →
      HasEqualLocalWeakH1DtN L (isoMat3 γ₁) (isoMat3 γ₂) (ball (qP L) (L / 8)) (ball (qM L) (L / 8)) →
      ∀ x ∈ closedBox L, γ₁ x = γ₂ x := by
  sorry

end AdjacentFaceCalderonAndObstruction3DChallenge
end
