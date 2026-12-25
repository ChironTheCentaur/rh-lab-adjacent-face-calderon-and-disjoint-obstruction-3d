/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Adjacent-Face 3D Calderón Uniqueness (Patches Anywhere), Quantitative Log Stability & Disjoint-Patch Obstruction
-/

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

/-- **Theorem B (AH106a): Adjacent-Face 3D Calderón Uniqueness with Patches ANYWHERE on the Two Faces:**
For conductivities `γ₁, γ₂ ∈ AffineAprioriClass` (unknown affine boundary layer, arbitrary interior core),
arbitrary open patches `V_D` meeting `∂Q_L` inside `{x₁ = L/2}` and `V_N` meeting `∂Q_L` inside `{x₀ = L/2}`
(any size, any location, NOT required to touch the common edge!) with exact doubly-local weak `H¹(Q_L)` DtN
data on `V_D × V_N` uniquely determine `γ₁ = γ₂` everywhere on `[-L/2, L/2]³`. -/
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
    ∀ x ∈ closedBox L, γ₁ x = γ₂ x := by
  sorry

/-- **Non-Vacuity of Theorem B:** non-constant witness `√γ = 4L + x₀` with disjoint centre patches
of radius `L/4` staying a distance `L/4` away from the common edge. -/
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
  sorry

/-- **Adjacent-Face 3D Calderón Quantitative Logarithmic Stability (PS-ADJ):**
For open patches `V_D, V_N` (possibly disjoint) containing radius-`r` half-discs on adjacent faces at
an edge point `(L/2, L/2, z)`, there exist `K, ε₀ > 0` depending only on the class and geometry such
that `ε`-close doubly-local weak `H¹(Q_L)` DtN data (`0 < ε < ε₀`) imply
`|γ₁ x - γ₂ x| ≤ K (log (1/ε))^{-(2/5)·2α/(2α+3)}` everywhere on `[-L/2, L/2]³`. -/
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
  sorry

/-- **Non-Vacuity of Adjacent-Face Logarithmic Stability** for every noise level `ε ≥ 0` on disjoint patches. -/
theorem adjacent_face_calderon_log_stability_nonvacuous_3d {L R : ℝ} (hL : 0 < L) (hRL : 2 * R < L) :
    ∃ γ : R3 → ℝ, AffineAprioriClass L R (L ^ 2) ((7 * L) ^ 2) (10 * L) 2 1 0 1 0 γ ∧
      (∃ x ∈ closedBox L, ∃ y ∈ closedBox L, γ x ≠ γ y) ∧
      IsOpen {x : R3 | x 0 < x 1} ∧ IsOpen {x : R3 | x 1 < x 0} ∧
      Disjoint {x : R3 | x 0 < x 1} {x : R3 | x 1 < x 0} ∧
      (∀ z r : ℝ, ∀ x, IsBoxBdryPoint L x → x 1 = L / 2 → x 0 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ {x : R3 | x 0 < x 1}) ∧
      (∀ z r : ℝ, ∀ x, IsBoxBdryPoint L x → x 0 = L / 2 → x 1 < L / 2 → ‖x - edgePt L z‖ < r → x ∈ {x : R3 | x 1 < x 0}) ∧
      ∀ ε : ℝ, 0 ≤ ε → HasLocalWeakH1DtNClose L (isoMat3 γ) (isoMat3 γ) {x : R3 | x 0 < x 1} {x : R3 | x 1 < x 0} ε := by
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
    HasLocalWeakH1DtNClose L (isoMat3 γ) (isoMat3 fun _ => 1) V_D V_N 0 := by
  sorry

/-- **Sharpness / Complete Disjoint-Patch Non-Uniqueness (Same Face, Adjacent Faces & Opposite Faces):**
explicit smooth witness `√γ = 1 + (x₀ - L/2)(x₁ - L/2)/(4L²)` (`γ(0) ≠ 1`) breaking `AffineLayer` for
every `σ ≤ L/2` and proving disjoint-patch uniqueness fails on same/adjacent faces (and even inside
`AffineLayerClass` on opposite faces). -/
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
  sorry

/-- **Theorem C (Separate-Patch Adjacent-Face Log-Log Stability, Patches Anywhere — SS4 + SS5):**
Under the exact hypotheses of Theorem B (arbitrary open patches `V_D` on `{x₁ = L/2}` and `V_N` on
`{x₀ = L/2}`, NOT required to touch the common edge), there exist uniform `K, ε₀ > 0` such that
`ε`-close doubly-local weak `H¹(Q_L)` DtN data (`0 < ε < ε₀`) imply
`|γ₁ x - γ₂ x| ≤ K (log (log (1 / ε)))^{-(2/5)·2α/(2α+3)}` everywhere on `[-L/2, L/2]³`. -/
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
  sorry

/-- **Two-Conductivity Separation Witness for Separate-Patch Log-Log Stability:**
Exhibits two genuinely different conductivities (`√γ₁ = 4L + x₀` vs `γ₂ = (4L)²`) on disjoint centre
patches staying distance `L/4` from the edge, satisfying the log-log stability bound and proving their
local DtN maps cannot be `ε`-close for sufficiently small `ε > 0`. -/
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
  sorry

end AdjacentFaceCalderonObstruction3DChallenge
end
