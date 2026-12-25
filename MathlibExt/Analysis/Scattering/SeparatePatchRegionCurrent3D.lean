/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D
public import MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D

/-!
# The current on a reflected region next to the edge (SS4b)

Rung SS4b of the separate-patch stability plan (`ah106a-adjface/sep-stab/ss4/STATUS_SS4.md`).
The input `f` of the second face continuation sits on the face `{x₁ = L/2}` within `β` of it
(after thinning its extension: only its boundary values matter), so `w = s u_f` is harmonic and
vanishes on the face `{x₀ = L/2}` on the whole thick region `{x₁ < L/2 - 2β}`. The odd reflection
across `{x₀ = L/2}` (rung SS4a) gives one `W`, smooth and harmonic on the reflected region
`reflO`, zero on the plane, and Green's identity turns the DtN pairing against any output `H`
supported in `edgeN` (next to the face `{x₀ = L/2}`, at distance `≥ 3β` from the edge) into the
face integral `∫ H (a + l·x) ∂₀W`.

* `band`: a one-dimensional smooth band cut-off.
* `reflO`, `reflRegion_reflO`: the reflected region.
* `eq_zero_of_ae_oddRefl`: a continuous representative of an odd reflection vanishes on the plane.
* **`exists_region_current`**.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D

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
open MathlibExt.Analysis.Scattering.AffineLayerLogStability3D
open MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D
open MathlibExt.Analysis.Scattering.EdgeDipoleImages3D hiding R3
open MathlibExt.Analysis.Scattering.EdgeDtNKernel3D
open MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D
open MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D
open MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D
open MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D
open MathlibExt.Analysis.Scattering.CoreEnergyDuality3D
open MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D

variable {L z ρ : ℝ}

open MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D
open MathlibExt.Analysis.Scattering.FaceReflectionWeyl3D
open MathlibExt.Analysis.PDE.CoordReflectWeyl
open MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D
open MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D

local notation "pdN" => MathlibExt.Analysis.PDE.SchrodingerCarleman3D.pd

/-! ## Cut-offs -/

section Cutoff

/-- A one-dimensional band cut-off: `1` on `[lo, hi]`, `0` off `(lo - m, hi + m)`. -/
def band (lo hi m t : ℝ) : ℝ :=
  Real.smoothTransition ((t - lo + m) / m) * Real.smoothTransition ((hi + m - t) / m)

theorem contDiff_band (lo hi m : ℝ) : ContDiff ℝ ∞ (band lo hi m) := by
  unfold band
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem band_eq_one {lo hi m t : ℝ} (hm : 0 < m) (h1 : lo ≤ t) (h2 : t ≤ hi) :
    band lo hi m t = 1 := by
  unfold band
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hm]; linarith),
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hm]; linarith), one_mul]

theorem band_eq_zero {lo hi m t : ℝ} (hm : 0 < m) (h : t ≤ lo - m ∨ hi + m ≤ t) :
    band lo hi m t = 0 := by
  unfold band
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := (hi + m - t) / m)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le), mul_zero]

theorem band_nonneg (lo hi m t : ℝ) : 0 ≤ band lo hi m t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem band_le_one (lo hi m t : ℝ) : band lo hi m t ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem tsupport_band_subset {lo hi m : ℝ} (hm : 0 < m) :
    tsupport (band lo hi m) ⊆ Icc (lo - m) (hi + m) := by
  refine closure_minimal (fun t ht => ?_) isClosed_Icc
  by_contra hn
  rw [mem_Icc, not_and_or, not_le, not_le] at hn
  exact ht (band_eq_zero hm (hn.imp le_of_lt le_of_lt))

/-- A smooth cut-off in `x₀`: `0` for `x₀ ≤ a`, `1` for `x₀ ≥ b`. -/
def cutX (a b : ℝ) (x : R3) : ℝ := Real.smoothTransition ((x 0 - a) / (b - a))

theorem contDiff_cutX (a b : ℝ) : ContDiff ℝ ∞ (cutX a b) := by
  unfold cutX
  have h0 : ContDiff ℝ ∞ (fun x : R3 => x 0) := by fun_prop
  exact Real.smoothTransition.contDiff.comp ((h0.sub contDiff_const).div_const _)

theorem cutX_eq_zero {a b : ℝ} (hab : a < b) {x : R3} (hx : x 0 ≤ a) : cutX a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem cutX_eq_one {a b : ℝ} (hab : a < b) {x : R3} (hx : b ≤ x 0) : cutX a b x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

/-- A smooth cut-off in `x₁`: `0` for `x₁ ≥ L/2 - β`, `1` for `x₁ ≤ L/2 - 2β`. -/
def cutY (L β : ℝ) (x : R3) : ℝ := Real.smoothTransition ((L / 2 - β - x 1) / β)

theorem contDiff_cutY (L β : ℝ) : ContDiff ℝ ∞ (cutY L β) := by
  unfold cutY
  have h0 : ContDiff ℝ ∞ (fun x : R3 => x 1) := by fun_prop
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub h0).div_const _)

theorem cutY_eq_zero {L β : ℝ} (hβ : 0 < β) {x : R3} (hx : L / 2 - β ≤ x 1) : cutY L β x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hβ.le)

theorem cutY_eq_one {L β : ℝ} (hβ : 0 < β) {x : R3} (hx : x 1 ≤ L / 2 - 2 * β) :
    cutY L β x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hβ]; linarith)

end Cutoff

theorem continuous_coord (j : Fin 3) : Continuous (fun x : R3 => x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

theorem inner_b3 (j : Fin 3) (x : R3) : ⟪b3 j, x⟫ = x j := by
  simp [b3, EuclideanSpace.inner_single_left]

/-- Coordinate hyperplanes are Lebesgue-null. -/
theorem ae_coord_ne (k : Fin 3) (c : ℝ) : ∀ᵐ x ∂(volume : Measure R3), x k ≠ c := by
  have hvol : volume {x : R3 | x k = c} = 0 := by
    have hfm : MeasurableSet {x : R3 | x k = c} :=
      (isClosed_eq (continuous_coord k) continuous_const).measurableSet
    have hpre : boxCoordEquiv b3 ⁻¹' {x : R3 | x k = c} =
        Set.univ.pi (fun m : Fin 3 => if m = k then {c} else Set.univ) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
      have hk : (boxCoordEquiv b3 v) k = v k := by
        have h := boxCoordEquiv_inner b3 v k
        rwa [inner_b3] at h
      rw [hk]
      constructor
      · intro h m; by_cases hmk : m = k <;> simp [hmk, h]
      · intro h; simpa using h k
    rw [← (measurePreserving_boxCoordEquiv b3).measure_preimage hfm.nullMeasurableSet, hpre,
      volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  rw [ae_iff]
  simpa using hvol

/-- Vanishing at every boundary point gives `VanishesBoxBdryR`. -/
theorem vanishesBoxBdryR_of_bdry {L : ℝ} (hL : 0 < L) {f : R3 → ℝ}
    (hf : ∀ x, IsBoxBdryPoint L x → f x = 0) : VanishesBoxBdryR L f := by
  have hL2 : |L / 2| = L / 2 := abs_of_pos (by linarith)
  have hL2' : |-L / 2| = L / 2 := by rw [neg_div, abs_neg, hL2]
  intro j y hy
  exact ⟨hf _ (AdjacentFaceKernelBound3D.isBoxBdryPoint_boxPoint j hL2 hy),
    hf _ (AdjacentFaceKernelBound3D.isBoxBdryPoint_boxPoint j hL2' hy)⟩

/-- `L²` comparison of value components. -/
theorem norm_h1ValLp_le_of_ae {L : ℝ} {w u : H1Box3 L} {K : ℝ}
    (h : ∀ᵐ x ∂(μBox3 L), |h1c w 0 x| ≤ K * |h1c u 0 x|) :
    ‖h1ValLp L w‖ ≤ K * ‖h1ValLp L u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [valProjCLM.coeFn_compLpL (p := 2) (μ := μBox3 L) w.1,
    valProjCLM.coeFn_compLpL (p := 2) (μ := μBox3 L) u.1, h] with x hw hu hx
  change ‖(valProjCLM.compLpL 2 (μBox3 L) w.1 : R3 → ℝ) x‖ ≤
    K * ‖(valProjCLM.compLpL 2 (μBox3 L) u.1 : R3 → ℝ) x‖
  rw [hw, hu, Real.norm_eq_abs, Real.norm_eq_abs]
  exact hx

/-! ## The reflected region and the output region -/

section Regions

variable {L : ℝ}

/-- The reflected region: a thick slab around the face `{x₀ = L/2}`, stopped at `2β` below the
face `{x₁ = L/2}` and inside the faces `x₁ = -L/2`, `x₂ = ±L/2`. -/
def reflO (L R₁ β : ℝ) : Set R3 :=
  {x | R₁ < x 0 ∧ x 0 < L - R₁ ∧ -L / 2 < x 1 ∧ x 1 < L / 2 - 2 * β ∧ |x 2| < L / 2}

theorem isOpen_reflO (L R₁ β : ℝ) : IsOpen (reflO L R₁ β) := by
  have h0 := continuous_coord 0
  have h1 := continuous_coord 1
  have h2 := (continuous_coord 2).abs
  exact (isOpen_lt continuous_const h0).inter ((isOpen_lt h0 continuous_const).inter
    ((isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
      (isOpen_lt h2 continuous_const))))

theorem reflRegion_reflO {R₁ β : ℝ} (hR₁ : -L / 2 < R₁) (hβ : 0 ≤ β) :
    ReflRegion L 0 (reflO L R₁ β) where
  isOpen := isOpen_reflO L R₁ β
  symm := fun x hx => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [coordReflect_apply_self]; linarith
    · rw [coordReflect_apply_self]; linarith
    · rw [coordReflect_apply_ne (by decide)]; exact h3
    · rw [coordReflect_apply_ne (by decide)]; exact h4
    · rw [coordReflect_apply_ne (by decide)]; exact h5
  side := fun x hx j hj => by
    obtain ⟨-, -, h3, h4, h5⟩ := hx
    fin_cases j
    · exact absurd rfl hj
    · change |x 1| < L / 2
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · exact h5
  lower := fun x hx => by linarith [hx.1]

/-- The output region next to the face `{x₀ = L/2}`: within `(L/2 - R₀)/4` of it, at least `3β`
below the face `{x₁ = L/2}`, and at least `e` inside the other three faces. -/
def edgeN (L R₀ β e : ℝ) : Set R3 :=
  {x | |x 0 - L / 2| < (L / 2 - R₀) / 4 ∧ -L / 2 + e < x 1 ∧ x 1 < L / 2 - 3 * β ∧
    |x 2| < L / 2 - e}

theorem isOpen_edgeN (L R₀ β e : ℝ) : IsOpen (edgeN L R₀ β e) := by
  have h0 : Continuous (fun x : R3 => |x 0 - L / 2|) :=
    ((continuous_coord 0).sub continuous_const).abs
  have h1 := continuous_coord 1
  have h2 := (continuous_coord 2).abs
  exact (isOpen_lt h0 continuous_const).inter ((isOpen_lt continuous_const h1).inter
    ((isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)))

theorem edgeN_subset_reflO {R₀ β e : ℝ} (hβ : 0 ≤ β) (he : 0 ≤ e) :
    edgeN L R₀ β e ⊆ reflO L ((R₀ + L / 2) / 2) β := fun x hx => by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  have h0' := abs_lt.1 h0
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- A boundary point of the box in `edgeN` lies on the output face. -/
theorem edgeN_bdry (hL : 0 < L) {R₀ β e : ℝ} (hR₀ : 0 ≤ R₀) (hβ : 0 ≤ β) (he : 0 ≤ e) {j : Fin 3}
    {t : ℝ} {y : Fin 2 → ℝ} (ht : |t| = L / 2) (hx : boxPoint b3 j t y ∈ edgeN L R₀ β e) :
    j = 0 ∧ t = L / 2 := by
  obtain ⟨x, hxdef⟩ : ∃ x, x = boxPoint b3 j t y := ⟨_, rfl⟩
  rw [← hxdef] at hx
  have hj : x j = t := by rw [hxdef]; exact boxPoint_self j t y
  obtain ⟨h0, h1, h2, h3⟩ := hx
  have hside : ∀ k : Fin 3, k ≠ 0 → |x k| < L / 2 := fun k hk => by
    fin_cases k
    · exact absurd rfl hk
    · change |x 1| < L / 2
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · change |x 2| < L / 2
      exact lt_of_lt_of_le h3 (by linarith)
  by_cases hj0 : j = 0
  · subst hj0
    refine ⟨rfl, ?_⟩
    rw [hj] at h0
    rcases abs_eq (by linarith : 0 ≤ L / 2) |>.1 ht with h | h
    · exact h
    · exfalso; rw [h, abs_lt] at h0; linarith
  · exfalso
    have := hside j hj0
    rw [hj, ht] at this
    exact lt_irrefl _ this

theorem edgeN_eq_zero_of_bdry (hL : 0 < L) {R₀ β e : ℝ} (hR₀ : 0 ≤ R₀) (hβ : 0 ≤ β) (he : 0 ≤ e)
    {f : R3 → ℝ} (hf : tsupport f ⊆ edgeN L R₀ β e) {j : Fin 3} {t : ℝ} {y : Fin 2 → ℝ}
    (ht : |t| = L / 2) (hjt : j ≠ 0 ∨ t ≠ L / 2) : f (boxPoint b3 j t y) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hx => ?_
  obtain ⟨h1, h2⟩ := edgeN_bdry hL hR₀ hβ he ht (hf hx)
  rcases hjt with h | h
  · exact h h1
  · exact h h2

theorem isBounded_edgeN (L R₀ β e : ℝ) (hL : 0 < L) (hR₀ : 0 ≤ R₀) (hβ : 0 ≤ β) (he : 0 ≤ e) :
    Bornology.IsBounded (edgeN L R₀ β e) := by
  refine (Metric.isBounded_closedBall (x := (0 : R3)) (r := 2 * L)).subset fun x hx => ?_
  rw [mem_closedBall, dist_zero_right]
  refine (norm_le_two_supNorm3 x).trans ?_
  obtain ⟨h0, h1, h2, h3⟩ := hx
  have h0' := abs_lt.1 h0
  have : supNorm3 x ≤ L := max_le (abs_le.2 ⟨by linarith, by linarith⟩)
    (max_le (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith))
  linarith

end Regions

/-- A continuous representative of an odd reflection vanishes on the reflection plane. -/
theorem eq_zero_of_ae_oddRefl {L : ℝ} {k : Fin 3} {O : Set R3} (hO : ReflRegion L k O)
    {W F : R3 → ℝ} (hW : ∀ x ∈ O, ContinuousAt W x)
    (hrep : ∀ᵐ y ∂(volume.restrict O), W y = oddRefl k (L / 2) F y) :
    ∀ x ∈ O, x k = L / 2 → W x = 0 := by
  set R := coordReflect k (L / 2) with hR
  have hpre : R ⁻¹' O = O := by
    ext x
    refine ⟨fun hx => ?_, fun hx => hO.symm x hx⟩
    have := hO.symm _ hx
    rwa [hR, coordReflect_coordReflect] at this
  have hmp : MeasurePreserving R (volume.restrict O) (volume.restrict O) := by
    have := (measurePreserving_coordReflect k (L / 2)).restrict_preimage
      hO.isOpen.measurableSet
    rwa [hpre] at this
  have hrep' : ∀ᵐ y ∂(volume.restrict O), W (R y) = oddRefl k (L / 2) F (R y) :=
    hmp.quasiMeasurePreserving.ae hrep
  have hae : (fun y => -W (R y)) =ᵐ[volume.restrict O] W := by
    filter_upwards [hrep, hrep'] with y h1 h2
    rw [h2, hR, oddRefl_comp, neg_neg, h1]
  have hcR : Continuous R := (contDiff_coordReflect (n := 1) k (L / 2)).continuous
  have hc1 : ContinuousOn (fun y => -W (R y)) O := fun y hy =>
    ((hW _ (hO.symm y hy)).comp hcR.continuousAt).neg.continuousWithinAt
  have hc2 : ContinuousOn W O := fun y hy => (hW y hy).continuousWithinAt
  have heq := Measure.eqOn_open_of_ae_eq hae hO.isOpen hc1 hc2
  intro x hx hxk
  have h := heq hx
  simp only [hR, coordReflect_eq_self_iff.2 hxk] at h
  linarith

/-! ## The current formula on the reflected region -/

section Current

variable {L σ m A c C : ℝ} {γ s : R3 → ℝ} {a : ℝ} {l : Fin 3 → ℝ}

set_option maxHeartbeats 1600000 in
-- one long proof: the Green-identity assembly of `localCurrent_of_layer` with a cut-off.
/-- **The region current (SS4b).** Let `f` be an input whose boundary values agree with those of
an `f'` vanishing on `{x₁ ≤ L/2 - β}`. Then `w' = (cut-off) · s · (u_f - f')` lies in `H¹₀`, and
there is one `W`, smooth and harmonic on the reflected region `reflO L R₁ β` (`R₁ = (R₀+L/2)/2`),
zero on the plane `{x₀ = L/2}` there and a.e. equal to the odd reflection of `w'`, such that the
DtN pairing of `f` against every output `H` supported in `edgeN L R₀ β e` is the face integral
of `H (a + l·x) ∂₀W`. -/
theorem exists_region_current (hL : 0 < L) (hc : 0 < c) (hm : 0 < m)
    (h : AffineLayer L σ m A γ s a l) (hγ : Continuous γ) (hb : ∀ x, c ≤ γ x ∧ γ x ≤ C)
    {R₀ β e : ℝ} (hσR : σ ≤ R₀) (hR₀ : 0 ≤ R₀) (hR₀L : R₀ < L / 2) (hβ : 0 < β) (he : 0 < e)
    {f f' : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f')
    (hff' : ∀ x, IsBoxBdryPoint L x → f x = f' x) (hf'0 : ∀ x : R3, x 1 ≤ L / 2 - β → f' x = 0) :
    ∃ (w' : H1Box3 L) (W : R3 → ℝ), w' ∈ H10Box3 L hL ∧
      ‖h1ValLp L w'‖ ≤ A * ‖h1ValLp L (weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ)
        (isAnisoElliptic_isoMat3 hb) (embH1 L hL f (contDiff_one_of_top hf)) -
          embH1 L hL f' (contDiff_one_of_top hf'))‖ ∧
      (∀ x ∈ reflO L ((R₀ + L / 2) / 2) β, ContDiffAt ℝ ∞ W x) ∧
      (∀ x ∈ reflO L ((R₀ + L / 2) / 2) β, Δ W x = 0) ∧
      (∀ x ∈ reflO L ((R₀ + L / 2) / 2) β, x 0 = L / 2 → W x = 0) ∧
      (∀ᵐ y ∂(volume.restrict (reflO L ((R₀ + L / 2) / 2) β)),
        W y = oddRefl 0 (L / 2) (val0 w') y) ∧
      ∀ H : R3 → ℝ, ∀ hH : ContDiff ℝ ∞ H, tsupport H ⊆ edgeN L R₀ β e →
        weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
            (embH1 L hL f (contDiff_one_of_top hf)) (embH1 L hL H (contDiff_one_of_top hH)) =
          ∫ y in boxCube 2 L, H (boxPoint b3 0 (L / 2) y) *
            (affineFn a l (boxPoint b3 0 (L / 2) y) * pdN W 0 (boxPoint b3 0 (L / 2) y)) := by
  -- levels
  set R₁ := (R₀ + L / 2) / 2 with hR₁
  set a₀ := R₀ + (R₁ - R₀) / 3 with ha₀
  set b₀ := R₀ + 2 * (R₁ - R₀) / 3 with hb₀
  have hab : a₀ < b₀ := by rw [ha₀, hb₀, hR₁]; linarith
  have hbR : b₀ < R₁ := by rw [hb₀, hR₁]; linarith
  have hR₁lo : -L / 2 < R₁ := by rw [hR₁]; linarith
  have hA0 : 0 ≤ A := hm.le.trans ((h.bnd 0).1.trans (h.bnd 0).2)
  set O := reflO L R₁ β with hOdef
  set E := edgeN L R₀ β e with hEdef
  have hEO : E ⊆ O := edgeN_subset_reflO hβ.le he.le
  -- the lift and `w = s u`
  set G := embH1 L hL f (contDiff_one_of_top hf) with hG
  set G' := embH1 L hL f' (contDiff_one_of_top hf') with hG'
  set u := weakAnisoDirichletLift hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) G
    with hu
  set w := h1MulSmooth L h.contDiff u with hw
  -- the cut-off and `w'`
  set χ : R3 → ℝ := fun x => cutX a₀ b₀ x * cutY L β x with hχdef
  have hχ : ContDiff ℝ 2 χ := ((contDiff_cutX a₀ b₀).mul (contDiff_cutY L β)).of_le (by simp)
  have hζ : ContDiff ℝ 2 (fun x => χ x * s x) := hχ.mul h.contDiff
  set w' := h1MulSmooth L hζ (u - G') with hw'
  have hGG' : G - G' ∈ H10Box3 L hL := by
    rw [hG, hG', ← embH1_sub]
    have hd : ContDiff ℝ 2 (f - f') := (hf.sub hf').of_le (by simp)
    exact embH1_mem_H10Box3 hL hd (vanishesBoxBdryR_of_bdry hL fun x hx => by
      simp [hff' x hx])
  have huG' : u - G' ∈ H10Box3 L hL := by
    have := (H10Box3 L hL).add_mem (weakAnisoDirichletLift_sub_mem hL hc
      (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) G) hGG'
    rwa [sub_add_sub_cancel] at this
  have hw'0 : w' ∈ H10Box3 L hL := h1MulSmooth_mem_H10 hL hζ huG'
  -- `w'` and `w` have the same gradient on `S = {x₀ > b₀, x₁ < L/2 - 2β}`
  set S : Set R3 := {x | b₀ < x 0 ∧ x 1 < L / 2 - 2 * β} with hSdef
  have hSo : IsOpen S :=
    (isOpen_lt continuous_const (continuous_coord 0)).inter
      (isOpen_lt (continuous_coord 1) continuous_const)
  have hjet' : ∀ᵐ x ∂(μBox3 L), x ∈ S → ∀ j : Fin 3, h1c w' j.succ x = h1c w j.succ x := by
    filter_upwards [h1c_h1MulSmooth_ae L hζ (u - G'), h1c_sub_ae L u G',
      h1c_embH1_ae hL (contDiff_one_of_top hf'), h1c_h1MulSmooth_ae L h.contDiff u]
      with x hmul hsub hGx hwx hxS j
    have hev : χ =ᶠ[𝓝 x] fun _ => 1 := by
      have hS1 : {y : R3 | b₀ < y 0 ∧ y 1 < L / 2 - 2 * β} ∈ 𝓝 x := hSo.mem_nhds hxS
      refine Filter.mem_of_superset hS1 fun y hy => ?_
      simp only [mem_ofPred_eq, hχdef]
      rw [cutX_eq_one hab hy.1.le, cutY_eq_one hβ hy.2.le, one_mul]
    have hevζ : (fun y => χ y * s y) =ᶠ[𝓝 x] s :=
      hev.mono fun y hy => by simp only at hy ⊢; rw [hy, one_mul]
    have hev0 : f' =ᶠ[𝓝 x] fun _ => 0 := by
      have hS1 : {y : R3 | y 1 < L / 2 - β} ∈ 𝓝 x :=
        (isOpen_lt (continuous_coord 1) continuous_const).mem_nhds (by
          change x 1 < L / 2 - β; linarith [hxS.2])
      exact Filter.mem_of_superset hS1 fun y hy => hf'0 y (le_of_lt hy)
    have hb1 : χ x = 1 := hev.self_of_nhds
    have hgζ : gradVec (fun y => χ y * s y) x j = gradVec s x j := by
      unfold gradVec; rw [hevζ.fderiv_eq]
    have hf'x : f' x = 0 := hev0.self_of_nhds
    have hgf' : gradVec f' x j = 0 := by
      have := CoreEnergyDuality3D.gradVec_eq_zero_of_eventuallyEq hev0
      rw [this]
    rw [hmul.2 j, hsub 0, hsub j.succ, hGx.1, hGx.2 j, hgζ, hwx.2 j, hb1, hf'x, hgf']
    ring
  -- the value bound
  have hval : ‖h1ValLp L w'‖ ≤ A * ‖h1ValLp L (u - G')‖ := by
    refine norm_h1ValLp_le_of_ae ?_
    filter_upwards [h1c_h1MulSmooth_ae L hζ (u - G')] with x hmul
    rw [hmul.1, abs_mul]
    have h1 : |χ x| ≤ 1 := by
      have e1 := (Real.smoothTransition.nonneg ((x 0 - a₀) / (b₀ - a₀)))
      have e2 := (Real.smoothTransition.nonneg ((L / 2 - β - x 1) / β))
      have e3 := (Real.smoothTransition.le_one ((x 0 - a₀) / (b₀ - a₀)))
      have e4 := (Real.smoothTransition.le_one ((L / 2 - β - x 1) / β))
      simp only [hχdef, cutX, cutY]
      rw [abs_of_nonneg (mul_nonneg e1 e2)]
      nlinarith
    have h2 : |s x| ≤ A := by
      rw [abs_of_pos (hm.trans_le (h.bnd x).1)]; exact (h.bnd x).2
    have h3 : |χ x * s x| ≤ A := by
      rw [abs_mul]
      calc |χ x| * |s x| ≤ 1 * A := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = A := one_mul A
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  -- `w'` is weakly harmonic on `O`
  have hcoreO : ∀ {φ : R3 → ℝ}, tsupport φ ⊆ O → ∀ x, supNorm3 x < σ → φ x = 0 :=
    fun {φ} hφ x hx => image_eq_zero_of_notMem_tsupport fun h' => by
      have h1 := (hφ h').1
      have : x 0 ≤ supNorm3 x := (le_abs_self _).trans (le_max_left _ _)
      linarith
  have hharm : ∀ φ : R3 → ℝ, ∀ hφ : ContDiff ℝ ∞ φ, tsupport φ ⊆ O → VanishesBoxBdryR L φ →
      h1AnisoBilin L (fun _ => 1) w' (embH1 L hL φ (contDiff_one_of_top hφ)) = 0 := by
    intro φ hφ hφO hφb
    have hts : tsupport φ ⊆ S := hφO.trans fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2.2.2.1]⟩
    rw [bilin_one_congr hL hjet' (contDiff_one_of_top hφ) hts]
    have hlayer := CoreEnergyDuality3D.layerSupported_embH1 hL (contDiff_one_of_top hφ)
      (hcoreO hφO)
    rw [bilin_mul_lift hL hc hm h hγ hb G hlayer]
    have h0 : embH1 L hL φ (contDiff_one_of_top hφ) ∈ H10Box3 L hL :=
      embH1_mem_H10Box3 hL (hφ.of_le (by simp)) hφb
    rw [Finset.sum_eq_zero fun j _ => by rw [bdryForm_eq_zero hL j G h0, mul_zero], add_zero]
    exact weakAnisoDirichletLift_harmonic hL hc _ _ G _ (h1MulSmooth_mem_H10 hL _ h0)
  -- the reflected representative
  have hOreg : ReflRegion L 0 O := reflRegion_reflO hR₁lo hβ.le
  obtain ⟨W, hWc, hWΔ, hWrep⟩ := exists_harmonic_oddRefl_rep hL hw'0 hOreg hharm
  have hW0 : ∀ x ∈ O, x 0 = L / 2 → W x = 0 :=
    eq_zero_of_ae_oddRefl hOreg (fun x hx => (hWc x hx).continuousAt) hWrep
  refine ⟨w', W, hw'0, hval, hWc, hWΔ, hW0, hWrep, ?_⟩
  -- the cut-off `ψ = 1` on `E` with `tsupport ψ ⊆ O`
  set d₄ := (L / 2 - R₀) / 4 with hd₄
  have hd₄0 : 0 < d₄ := by rw [hd₄]; linarith
  set m₁ := min e β / 2 with hm₁
  have hm₁0 : 0 < m₁ := by rw [hm₁]; exact half_pos (lt_min he hβ)
  have hm₁e : m₁ ≤ e / 2 := by rw [hm₁]; linarith [min_le_left e β]
  have hm₁β : m₁ ≤ β / 2 := by rw [hm₁]; linarith [min_le_right e β]
  set ψ : R3 → ℝ := fun x => band (L / 2 - d₄) (L / 2 + d₄) (d₄ / 2) (x 0) *
    band (-L / 2 + e) (L / 2 - 3 * β) m₁ (x 1) * band (-L / 2 + e) (L / 2 - e) (e / 2) (x 2)
    with hψdef
  have hψ : ContDiff ℝ ∞ ψ := by
    have c0 : ContDiff ℝ ∞ (fun x : R3 => x 0) := by fun_prop
    have c1 : ContDiff ℝ ∞ (fun x : R3 => x 1) := by fun_prop
    have c2 : ContDiff ℝ ∞ (fun x : R3 => x 2) := by fun_prop
    exact (((contDiff_band _ _ _).comp c0).mul ((contDiff_band _ _ _).comp c1)).mul
      ((contDiff_band _ _ _).comp c2)
  have hψ1 : ∀ x ∈ E, ψ x = 1 := fun x hx => by
    obtain ⟨h0, h1, h2, h3⟩ := hx
    have h0' := abs_lt.1 h0
    have h3' := abs_lt.1 h3
    simp only [hψdef]
    rw [band_eq_one (half_pos hd₄0) (by linarith) (by linarith), band_eq_one hm₁0 h1.le h2.le,
      band_eq_one (half_pos he) (by linarith) (by linarith), one_mul, one_mul]
  have hψev : ∀ x ∈ E, ψ =ᶠ[𝓝 x] fun _ => 1 := fun x hx =>
    Filter.mem_of_superset ((isOpen_edgeN L R₀ β e).mem_nhds hx) fun y hy => hψ1 y hy
  have hψO : tsupport ψ ⊆ O := by
    intro x hx
    have hA := tsupport_mul_subset_left (f := fun x : R3 =>
      band (L / 2 - d₄) (L / 2 + d₄) (d₄ / 2) (x 0) * band (-L / 2 + e) (L / 2 - 3 * β) m₁ (x 1))
      hx
    have hC := tsupport_mul_subset_right (g := fun x : R3 =>
      band (-L / 2 + e) (L / 2 - e) (e / 2) (x 2)) hx
    have hA0 := tsupport_mul_subset_left hA
    have hB0 := tsupport_mul_subset_right hA
    have k0 := tsupport_band_subset (half_pos hd₄0)
      (tsupport_comp_subset_preimage _ (continuous_coord 0) hA0)
    have k1 := tsupport_band_subset hm₁0
      (tsupport_comp_subset_preimage _ (continuous_coord 1) hB0)
    have k2 := tsupport_band_subset (half_pos he)
      (tsupport_comp_subset_preimage _ (continuous_coord 2) hC)
    obtain ⟨k0a, k0b⟩ := k0
    obtain ⟨k1a, k1b⟩ := k1
    obtain ⟨k2a, k2b⟩ := k2
    have hR1d : L / 2 - R₁ = 2 * d₄ := by rw [hR₁, hd₄]; ring
    change R₁ < x 0 ∧ x 0 < L - R₁ ∧ -L / 2 < x 1 ∧ x 1 < L / 2 - 2 * β ∧ |x 2| < L / 2
    refine ⟨?_, ?_, ?_, ?_, abs_lt.2 ⟨?_, ?_⟩⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  -- the global smooth `U = ψ W`
  set U : R3 → ℝ := fun x => ψ x * W x with hUdef
  have hU : ContDiff ℝ ∞ U := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport ψ
    · exact hψ.contDiffAt.mul (hWc x (hψO hx))
    · have h0 : ψ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      exact h0.mono fun y hy => by simp only [hUdef] at hy ⊢; rw [hy, zero_mul]
  have hUW : ∀ x ∈ E, U =ᶠ[𝓝 x] W := fun x hx =>
    (hψev x hx).mono fun y hy => by simp only [hUdef] at hy ⊢; rw [hy, one_mul]
  have hΔU : ∀ x ∈ E, Δ U x = 0 := fun x hx => by
    rw [(laplacian_congr_nhds (hUW x hx)).self_of_nhds]; exact hWΔ x (hEO hx)
  have hU0 : ∀ x ∈ E, x 0 = L / 2 → U x = 0 := fun x hx hx0 => by
    rw [(hUW x hx).self_of_nhds]; exact hW0 x (hEO hx) hx0
  have hpdUW : ∀ x ∈ E, pdN U 0 x = pdN W 0 x := fun x hx => by
    change fderiv ℝ U x _ = fderiv ℝ W x _
    rw [(hUW x hx).fderiv_eq]
  -- the current formula
  intro H hH hHs
  have hE_b : ∀ x ∈ E, b₀ < x 0 := fun x hx => by
    have := (abs_lt.1 hx.1).1
    rw [hb₀, hR₁]; linarith
  have hcore : ∀ {f : R3 → ℝ}, tsupport f ⊆ E → ∀ x, supNorm3 x < σ → f x = 0 :=
    fun {f} hf x hx => image_eq_zero_of_notMem_tsupport fun h' => by
      have h1 := (abs_lt.1 (hf h').1).1
      have : x 0 ≤ supNorm3 x := (le_abs_self _).trans (le_max_left _ _)
      linarith
  have hH1 : ContDiff ℝ 1 H := contDiff_one_of_top hH
  set Ft : R3 → ℝ := fun x => affineFn a l x * H x with hFtdef
  have hFt : ContDiff ℝ ∞ Ft := (contDiff_affineFun a l).mul hH
  have hFt2 : ContDiff ℝ 2 Ft := hFt.of_le (by simp)
  have hU2 : ContDiff ℝ 2 U := hU.of_le (by simp)
  have hFts : tsupport Ft ⊆ E := tsupport_mul_subset_right.trans hHs
  have hFtsS : tsupport Ft ⊆ S := fun x hx =>
    ⟨hE_b x (hFts hx), by linarith [(hFts hx).2.2.1]⟩
  have hFtc : HasCompactSupport Ft :=
    ((isBounded_edgeN L R₀ β e hL hR₀ hβ.le he.le).subset hFts).isCompact_closure.of_isClosed_subset
      (isClosed_tsupport _) subset_closure
  -- step a: the pairing is the plain energy of `w` against `s H`
  have hlayF := CoreEnergyDuality3D.layerSupported_embH1 hL (contDiff_one_of_top hFt)
    (hcore hFts)
  have hinv : h1MulSmooth L (h.inv_contDiff hm) (embH1 L hL Ft (contDiff_one_of_top hFt)) =
      embH1 L hL H hH1 := by
    have e1 := CoreEnergyDuality3D.h1MulSmooth_embH1_layer hL h hH1 (hcore hHs)
    have e2 : embH1 L hL Ft (contDiff_one_of_top hFt) =
        h1MulSmooth L h.contDiff (embH1 L hL H hH1) := by rw [e1]; rfl
    rw [e2]
    exact CoreEnergyDuality3D.h1MulSmooth_inv_mul h.contDiff (h.ne_zero hm) _
  have hgFv : ∀ x, IsBoxBdryPoint L x → f x * Ft x = 0 := fun x hx => by
    by_cases hxt : x ∈ tsupport Ft
    · rw [hff' x hx, hf'0 x (by linarith [(hFts hxt).2.2.1]), zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hxt, mul_zero]
  have hbd : ∀ j, bdryForm j G (embH1 L hL Ft (contDiff_one_of_top hFt)) = 0 := fun j => by
    have hgF : ContDiff ℝ 2 (fun x => f x * Ft x) := (hf.mul hFt).of_le (by simp)
    have hgFv' : VanishesBoxBdryR L (fun x => f x * Ft x) := vanishesBoxBdryR_of_bdry hL hgFv
    have h1 := integral_weakGrad_eq_zero (embH1 L hL (fun _ => (1 : ℝ)) contDiff_const) hgF hgFv' j
    rw [← h1]
    unfold bdryForm
    refine integral_congr_ae ?_
    filter_upwards [h1c_embH1_ae hL (contDiff_one_of_top hf),
      h1c_embH1_ae hL (contDiff_one_of_top hFt),
      h1c_embH1_ae hL (contDiff_const : ContDiff ℝ 1 (fun _ : R3 => (1 : ℝ)))] with x e1 e2 e3
    simp only [h1c] at e1 e2 e3 ⊢
    rw [e1.1, e1.2 j, e2.1, e2.2 j, e3.1, e3.2 j,
      gradVec_mul (hf.differentiable (by simp)) (hFt.differentiable (by simp))]
    simp [gradVec]
    ring
  have hstepA : weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) G
      (embH1 L hL H hH1) =
        h1AnisoBilin L (fun _ => 1) w (embH1 L hL Ft (contDiff_one_of_top hFt)) := by
    rw [bilin_mul_lift hL hc hm h hγ hb G hlayF, hinv,
      Finset.sum_eq_zero fun j _ => by rw [hbd j, mul_zero], add_zero]
  -- step d: on the box side of `E`, `U` is `w'`
  have hstepD : ∫ x in boxSetND b3 L, val0 w' x * Δ Ft x =
      ∫ x in boxSetND b3 L, U x * Δ Ft x := by
    have hae1 := (ae_restrict_iff' hOreg.isOpen.measurableSet).1 hWrep
    refine setIntegral_congr_ae (measurableSet_boxSetND b3 L) ?_
    filter_upwards [hae1, ae_coord_ne 0 (L / 2)] with x hx hne hxb
    by_cases hxt : x ∈ tsupport Ft
    · have hxE := hFts hxt
      have hle : x 0 ≤ L / 2 := by
        have := (hxb 0).2
        rwa [inner_b3] at this
      have hlt : x 0 < L / 2 := lt_of_le_of_ne hle hne
      rw [(hUW x hxE).self_of_nhds, hx (hEO hxE), oddRefl_of_lt _ hlt]
    · rw [laplacian_eq_zero_of_notMem_tsupport hxt, mul_zero, mul_zero]
  -- step e: Green's identity on the box, twice
  have hL2 : |L / 2| = L / 2 := abs_of_pos (by linarith)
  have hL2' : |-L / 2| = L / 2 := by rw [neg_div, abs_neg, hL2]
  have hi : ∀ {f : R3 → ℝ}, Continuous f → IntegrableOn f (boxSetND b3 L) := fun hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have g1 := box_greens_first_identity_R3 hL hFt2 hU2
  have g2 := box_greens_first_identity_R3 hL hU2 hFt2
  have hz1 : ∀ x, Ft x * (∑ j : Fin 3, gradVec (fun z => gradVec U z j) x j) = 0 := fun x => by
    by_cases hx : x ∈ tsupport Ft
    · have : (∑ j : Fin 3, gradVec (fun z => gradVec U z j) x j) = 0 := by
        rw [show (∑ j : Fin 3, gradVec (fun z => gradVec U z j) x j) = lapR U x from rfl,
          lapR_eq_laplacian hU2, hΔU x (hFts hx)]
      rw [this, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hface1 : (∑ j : Fin 3, ∫ y in boxCube 2 L,
      (Ft (boxPoint b3 j (L / 2) y) * gradVec U (boxPoint b3 j (L / 2) y) j -
        Ft (boxPoint b3 j (-L / 2) y) * gradVec U (boxPoint b3 j (-L / 2) y) j)) =
      ∫ y in boxCube 2 L, Ft (boxPoint b3 0 (L / 2) y) * gradVec U (boxPoint b3 0 (L / 2) y) 0 := by
    have hz : ∀ j : Fin 3, ∫ y in boxCube 2 L,
        (Ft (boxPoint b3 j (L / 2) y) * gradVec U (boxPoint b3 j (L / 2) y) j -
          Ft (boxPoint b3 j (-L / 2) y) * gradVec U (boxPoint b3 j (-L / 2) y) j) =
        if j = 0 then ∫ y in boxCube 2 L,
          Ft (boxPoint b3 0 (L / 2) y) * gradVec U (boxPoint b3 0 (L / 2) y) 0 else 0 := by
      intro j
      split_ifs with hj
      · subst hj
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only
        rw [edgeN_eq_zero_of_bdry hL hR₀ hβ.le he.le hFts hL2' (Or.inr (by linarith)), zero_mul,
          sub_zero]
      · refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
        simp only [Pi.zero_apply]
        rw [edgeN_eq_zero_of_bdry hL hR₀ hβ.le he.le hFts hL2 (Or.inl hj),
          edgeN_eq_zero_of_bdry hL hR₀ hβ.le he.le hFts hL2' (Or.inl hj)]
        ring
    rw [Fin.sum_univ_three, hz 0, hz 1, hz 2]
    simp
  have hface2 : (∑ j : Fin 3, ∫ y in boxCube 2 L,
      (U (boxPoint b3 j (L / 2) y) * gradVec Ft (boxPoint b3 j (L / 2) y) j -
        U (boxPoint b3 j (-L / 2) y) * gradVec Ft (boxPoint b3 j (-L / 2) y) j)) = 0 := by
    have hpt : ∀ (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ), |t| = L / 2 →
        U (boxPoint b3 j t y) * gradVec Ft (boxPoint b3 j t y) j = 0 := by
      intro j t y ht
      by_cases hx : boxPoint b3 j t y ∈ tsupport Ft
      · obtain ⟨hj, htt⟩ := edgeN_bdry hL hR₀ hβ.le he.le ht (hFts hx)
        subst hj
        rw [hU0 _ (hFts hx) (by rw [boxPoint_self, htt]), zero_mul]
      · rw [CoreEnergyDuality3D.gradVec_eq_zero_of_eventuallyEq
          (notMem_tsupport_iff_eventuallyEq.1 hx), mul_zero]
    refine Finset.sum_eq_zero fun j _ => integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    simp only [Pi.zero_apply]
    rw [hpt j _ y hL2, hpt j _ y hL2', sub_zero]
  have hcU : ∀ j, Continuous (fun x => gradVec U x j) := fun j =>
    continuous_gradVec_coord_h1 (hU.of_le (by simp)) j
  have hcF : ∀ j, Continuous (fun x => gradVec Ft x j) := fun j =>
    continuous_gradVec_coord_h1 (hFt.of_le (by simp)) j
  have hlap : ∀ x, (∑ j : Fin 3, gradVec (fun z => gradVec Ft z j) x j) = Δ Ft x := fun x => by
    rw [show (∑ j : Fin 3, gradVec (fun z => gradVec Ft z j) x j) = lapR Ft x from rfl,
      lapR_eq_laplacian hFt2]
  have e1 : ∫ x in boxSetND b3 L, ∑ j : Fin 3, gradVec Ft x j * gradVec U x j =
      ∫ y in boxCube 2 L, Ft (boxPoint b3 0 (L / 2) y) * gradVec U (boxPoint b3 0 (L / 2) y) 0 := by
    rw [← hface1, ← g1]
    congr 1
    funext x
    rw [hz1 x, zero_add]
  have e2 : ∫ x in boxSetND b3 L, U x * Δ Ft x =
      -∫ x in boxSetND b3 L, ∑ j : Fin 3, gradVec Ft x j * gradVec U x j := by
    have e2' : ∫ x in boxSetND b3 L, (U x * Δ Ft x + ∑ j : Fin 3, gradVec U x j * gradVec Ft x j) =
        0 := by
      rw [← hface2, ← g2]; congr 1; funext x; rw [hlap]
    rw [integral_add (f := fun x => U x * Δ Ft x)
      (g := fun x => ∑ j : Fin 3, gradVec U x j * gradVec Ft x j)
      (hi (hU.continuous.mul (continuous_laplacian_real hFt2)))
      (hi (continuous_finsetSum _ fun j _ => (hcU j).mul (hcF j)))] at e2'
    have hA : ∫ x in boxSetND b3 L, ∑ j : Fin 3, gradVec U x j * gradVec Ft x j =
        ∫ x in boxSetND b3 L, ∑ j : Fin 3, gradVec Ft x j * gradVec U x j := by
      congr 1; funext x; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    linarith
  -- assemble
  rw [hstepA, ← bilin_one_congr hL hjet' (contDiff_one_of_top hFt) hFtsS,
    show h1AnisoBilin L (fun _ => 1) w' (embH1 L hL Ft (contDiff_one_of_top hFt)) =
      -∫ x in boxSetND b3 L, val0 w' x * Δ Ft x by
        rw [integral_box_mul_laplacian_eq_neg_bilin hL hw'0 hFt hFtc, neg_neg],
    hstepD, e2, neg_neg, e1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : boxPoint b3 0 (L / 2) y ∈ tsupport H
  · have hpd : gradVec U (boxPoint b3 0 (L / 2) y) 0 = pdN W 0 (boxPoint b3 0 (L / 2) y) :=
      hpdUW _ (hHs hy)
    simp only [hFtdef, hpd]
    ring
  · simp only [hFtdef, image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_mul]

end Current

end MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D
