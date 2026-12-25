/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D
public import MathlibExt.Analysis.Scattering.AffineLayerLogStability3D
public import MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D

/-!
# Adjacent-face Calderón: the last two steps of the assembly (AH106a P6, steps S5 and S6)

Two disjoint patches on two adjacent faces of the cube, `√γ` affine near the boundary. The paper
proof (`PAPER_PROOF_ADJACENT.md`, §4–§6) ends in three moves:

* **S4** (steps A–C of the P6 plan, other files): the data force `s₁(x) s₁(y) = s₂(x) s₂(y)` for
  `x` near the edge on one face and `y` near the edge on the other.
* **S5** (`layers_eq_of_product_eq`, here): that identity is a ratio gauge, which is trivial on
  adjacent faces (`adjacent_face_ratio_gauge_trivial`), so the two affine layers coincide.
* **S6** (`eq_of_layers_eq`, here): equal layers plus exact data on the two patches give full data
  (`full_data_of_patches` with `η → 0`), and full data give `γ₁ = γ₂` (`eq_of_overlapping_patches`).

## What is not claimed

Nothing here uses the data to get the product identity: that is S4 (steps A–C), carried by other
files of the P6 assembly.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D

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
open MathlibExt.Analysis.Scattering.EdgeDtNKernel3D
open MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D

/-! ## Step B: approximate identities with product tests -/

section StepB

/-- `θ₁(y₁) θ₂(y₂) η₁(w₁) η₂(w₂)` for `z = ((y₁, y₂), (w₁, w₂))`. -/
def prodTest (θ₁ θ₂ η₁ η₂ : ℝ → ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  θ₁ z.1.1 * θ₂ z.1.2 * (η₁ z.2.1 * η₂ z.2.2)

theorem integral_prodTest (θ₁ θ₂ η₁ η₂ : ℝ → ℝ) :
    ∫ z, prodTest θ₁ θ₂ η₁ η₂ z = ((∫ t, θ₁ t) * ∫ t, θ₂ t) * ((∫ t, η₁ t) * ∫ t, η₂ t) := by
  unfold prodTest
  rw [Measure.volume_eq_prod, integral_prod_mul (fun y : ℝ × ℝ => θ₁ y.1 * θ₂ y.2)
    (fun w : ℝ × ℝ => η₁ w.1 * η₂ w.2), Measure.volume_eq_prod, integral_prod_mul,
    integral_prod_mul]

/-- **Step B (approximate identities).** If `F` is continuous near `(p, q)` and its pairings with
all smooth product tests supported near `(p, q)` are bounded by `C` times the four `L¹` norms, then
`|F p q| ≤ C`. -/
theorem abs_le_of_product_bound {F : ℝ × ℝ → ℝ × ℝ → ℝ} {p q : ℝ × ℝ} {r C : ℝ} (hr : 0 < r)
    (hF : ContinuousOn (Function.uncurry F) (ball (p, q) r))
    (hb : ∀ θ₁ θ₂ η₁ η₂ : ℝ → ℝ, ContDiff ℝ ∞ θ₁ → ContDiff ℝ ∞ θ₂ → ContDiff ℝ ∞ η₁ →
      ContDiff ℝ ∞ η₂ → tsupport θ₁ ⊆ ball p.1 r → tsupport θ₂ ⊆ ball p.2 r →
      tsupport η₁ ⊆ ball q.1 r → tsupport η₂ ⊆ ball q.2 r →
      |∫ z, prodTest θ₁ θ₂ η₁ η₂ z * F z.1 z.2| ≤
        C * (((∫ t, |θ₁ t|) * ∫ t, |θ₂ t|) * ((∫ t, |η₁ t|) * ∫ t, |η₂ t|))) :
    |F p q| ≤ C := by
  have hFc : ContinuousAt (Function.uncurry F) (p, q) :=
    hF.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.continuousAt_iff.1 hFc ε hε
  set δ := min δ₀ r with hδdef
  have hδpos : 0 < δ := lt_min hδ₀ hr
  let bump : (c : ℝ) → ContDiffBump c := fun c =>
    ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let φ : ℝ → ℝ → ℝ := fun c => (bump c).normed volume
  have φnn : ∀ c t, 0 ≤ φ c t := fun c t => (bump c).nonneg_normed t
  have φint : ∀ c, ∫ t, φ c t = 1 := fun c => (bump c).integral_normed
  have φabs : ∀ c, ∫ t, |φ c t| = 1 := fun c => by
    simp_rw [abs_of_nonneg (φnn c _)]; exact φint c
  have φsupp : ∀ c t, φ c t ≠ 0 → dist t c < δ / 2 := fun c t ht => by
    have : t ∈ Function.support (φ c) := ht
    rwa [(bump c).support_normed_eq] at this
  have φtsupp : ∀ c, tsupport (φ c) ⊆ ball c r := fun c => by
    rw [(bump c).tsupport_normed_eq]
    exact closedBall_subset_ball (by simp only [bump]; linarith [min_le_right δ₀ r])
  set Φ := prodTest (φ p.1) (φ p.2) (φ q.1) (φ q.2) with hΦ
  have Φnn : ∀ z, 0 ≤ Φ z := fun z => by
    simp only [hΦ, prodTest]
    exact mul_nonneg (mul_nonneg (φnn _ _) (φnn _ _)) (mul_nonneg (φnn _ _) (φnn _ _))
  have Φsupp : ∀ z, Φ z ≠ 0 → dist z (p, q) < δ / 2 := fun z hz => by
    simp only [hΦ, prodTest, ne_eq, mul_eq_zero, not_or] at hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    have d1 : dist z.1 p < δ / 2 := by
      rw [Prod.dist_eq]; exact max_lt (φsupp _ _ h1) (φsupp _ _ h2)
    have d2 : dist z.2 q < δ / 2 := by
      rw [Prod.dist_eq]; exact max_lt (φsupp _ _ h3) (φsupp _ _ h4)
    rw [Prod.dist_eq]; exact max_lt d1 d2
  have Φcont : Continuous Φ := by
    have c := fun c => (bump c).continuous_normed (μ := volume)
    change Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      φ p.1 z.1.1 * φ p.2 z.1.2 * (φ q.1 z.2.1 * φ q.2 z.2.2)
    exact (((c _).comp (continuous_fst.comp continuous_fst)).mul
      ((c _).comp (continuous_snd.comp continuous_fst))).mul
      (((c _).comp (continuous_fst.comp continuous_snd)).mul
      ((c _).comp (continuous_snd.comp continuous_snd)))
  have Φint : ∫ z, Φ z = 1 := by rw [hΦ, integral_prodTest, φint, φint, φint, φint]; norm_num
  -- `Φ` vanishes off the closed ball of radius `δ/2`
  have Φts : tsupport Φ ⊆ closedBall (p, q) (δ / 2) :=
    closure_minimal (fun z hz => (Φsupp z hz).le) isClosed_closedBall
  have Φcs : HasCompactSupport Φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      (subset_tsupport _ |>.trans Φts)
  have hG : Continuous fun z => Φ z * F z.1 z.2 := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport Φ
    · have hzr : z ∈ ball (p, q) r := by
        have := Φts hz
        exact mem_ball.2 ((mem_closedBall.1 this).trans_lt (by
          linarith [min_le_right δ₀ r]))
      have : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => F z.1 z.2) z := by
        have h := hF.continuousAt (isOpen_ball.mem_nhds hzr)
        exact h
      exact Φcont.continuousAt.mul this
    · have h0 : Φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz
      refine (continuousAt_const (y := (0 : ℝ))).congr (h0.mono fun y hy => ?_)
      simp [hy]
  have hGint : Integrable fun z => Φ z * F z.1 z.2 :=
    hG.integrable_of_hasCompactSupport (Φcs.mul_right)
  have hΦint : Integrable Φ := Φcont.integrable_of_hasCompactSupport Φcs
  -- `|∫ Φ F - F p q| ≤ ε`
  have hclose : |(∫ z, Φ z * F z.1 z.2) - F p q| ≤ ε := by
    have e : (∫ z, Φ z * F z.1 z.2) - F p q = ∫ z, Φ z * (F z.1 z.2 - F p q) := by
      simp_rw [mul_sub]
      rw [integral_sub hGint (hΦint.mul_const _), integral_mul_const, Φint, one_mul]
    rw [e, ← Real.norm_eq_abs]
    calc ‖∫ z, Φ z * (F z.1 z.2 - F p q)‖ ≤ ∫ z, ε * Φ z := by
          refine norm_integral_le_of_norm_le (hΦint.const_mul ε) (Eventually.of_forall fun z => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Φnn z), mul_comm ε]
          by_cases hz : Φ z = 0
          · simp [hz]
          · refine mul_le_mul_of_nonneg_left ?_ (Φnn z)
            have hd : dist z (p, q) < δ₀ :=
              (Φsupp z hz).trans_le (by linarith [min_le_left δ₀ r])
            exact (hδ hd).le
      _ = ε := by rw [integral_const_mul, Φint, mul_one]
  have hB := hb (φ p.1) (φ p.2) (φ q.1) (φ q.2) (bump _).contDiff_normed (bump _).contDiff_normed
    (bump _).contDiff_normed (bump _).contDiff_normed (φtsupp _) (φtsupp _) (φtsupp _) (φtsupp _)
  rw [φabs, φabs, φabs, φabs] at hB
  have := abs_sub_abs_le_abs_sub (F p q) (∫ z, Φ z * F z.1 z.2)
  rw [abs_sub_comm] at this
  norm_num at hB
  linarith

end StepB

/-! ## Step C: a quadratic that is O(t³) along rays vanishes -/

section StepC

theorem eq_zero_of_abs_le_mul_nhdsGT {c K : ℝ} (h : ∀ t ∈ Ioo (0 : ℝ) 1, |c| ≤ K * t) : c = 0 := by
  have hlim : Tendsto (fun t : ℝ => K * t) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_const_mul K).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  refine abs_nonpos_iff.1 (ge_of_tendsto hlim ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  exact h t ht

/-- A quadratic `c₀ + c₁ t + c₂ t²` that is `O(t³)` on `(0, 1)` vanishes identically. -/
theorem quadratic_eq_zero_of_cubic_bound {c₀ c₁ c₂ M : ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, |c₀ + c₁ * t + c₂ * t ^ 2| ≤ M * t ^ 3) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hM : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ M := fun t ht => by
    have := (abs_nonneg _).trans (h t ht)
    exact nonneg_of_mul_nonneg_left this (pow_pos ht.1 3)
  have hM0 : 0 ≤ M := hM (1 / 2) ⟨by norm_num, by norm_num⟩
  have h0 : c₀ = 0 := by
    refine eq_zero_of_abs_le_mul_nhdsGT (K := |c₁| + |c₂| + M) fun t ht => ?_
    have h1 := h t ht
    have ht0 := ht.1.le
    have ht1 := ht.2.le
    have e : c₀ = (c₀ + c₁ * t + c₂ * t ^ 2) - c₁ * t - c₂ * t ^ 2 := by ring
    have a1 : |c₁ * t| ≤ |c₁| * t := by rw [abs_mul, abs_of_nonneg ht0]
    have a2 : |c₂ * t ^ 2| ≤ |c₂| * t := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 2)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    have a3 : M * t ^ 3 ≤ M * t :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_le_one₀ ht0 ht1 (n := 2)]) hM0
    calc |c₀| = |(c₀ + c₁ * t + c₂ * t ^ 2) - c₁ * t - c₂ * t ^ 2| := by rw [← e]
      _ ≤ |c₀ + c₁ * t + c₂ * t ^ 2| + |c₁ * t| + |c₂ * t ^ 2| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ (|c₁| + |c₂| + M) * t := by nlinarith
  subst h0
  have h1 : c₁ = 0 := by
    refine eq_zero_of_abs_le_mul_nhdsGT (K := |c₂| + M) fun t ht => ?_
    have h1 := h t ht
    have ht0 := ht.1
    have ht1 := ht.2.le
    have e : |0 + c₁ * t + c₂ * t ^ 2| = t * |c₁ + c₂ * t| := by
      rw [show (0 : ℝ) + c₁ * t + c₂ * t ^ 2 = t * (c₁ + c₂ * t) by ring, abs_mul,
        abs_of_pos ht0]
    rw [e] at h1
    have h2 : |c₁ + c₂ * t| ≤ M * t ^ 2 := by
      have : t * |c₁ + c₂ * t| ≤ t * (M * t ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this ht0
    have a2 : |c₂ * t| ≤ |c₂| * t := by rw [abs_mul, abs_of_pos ht0]
    have a3 : M * t ^ 2 ≤ M * t := mul_le_mul_of_nonneg_left (by nlinarith) hM0
    have e2 : c₁ = (c₁ + c₂ * t) - c₂ * t := by ring
    calc |c₁| = |(c₁ + c₂ * t) - c₂ * t| := by rw [← e2]
      _ ≤ |c₁ + c₂ * t| + |c₂ * t| := abs_sub _ _
      _ ≤ (|c₂| + M) * t := by nlinarith
  subst h1
  refine ⟨rfl, rfl, eq_zero_of_abs_le_mul_nhdsGT (K := M) fun t ht => ?_⟩
  have h1 := h t ht
  have ht0 := ht.1
  rw [show (0 : ℝ) + 0 * t + c₂ * t ^ 2 = t ^ 2 * c₂ by ring, abs_mul,
    abs_of_pos (pow_pos ht0 2)] at h1
  have : t ^ 2 * |c₂| ≤ t ^ 2 * (M * t) := by nlinarith
  exact le_of_mul_le_mul_left this (pow_pos ht0 2)

/-- **Step C, abstract form.** Let `s₁, s₂` be affine along the ray `e + t u` and `r₁, r₂` along the
ray `f + t v`, and let `K` be homogeneous of degree `-3` along them,
`K(e + t u, f + t v) = K(e + u, f + v) / t³`, with `K(e + u, f + v) ≠ 0`. If `|P K|` stays bounded
for `t ∈ (0, 1)`, where `P(x, w) = s₁(x) r₁(w) − s₂(x) r₂(w)`, then `P(e + u, f + v) = 0`. -/
theorem product_eq_of_kernel_bound {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (s₁ s₂ : E → ℝ) (r₁ r₂ : F → ℝ) (K : E → F → ℝ) (e u : E) (f v : F) (M : ℝ)
    (hs₁ : ∀ t : ℝ, s₁ (e + t • u) = s₁ e + t * (s₁ (e + u) - s₁ e))
    (hs₂ : ∀ t : ℝ, s₂ (e + t • u) = s₂ e + t * (s₂ (e + u) - s₂ e))
    (hr₁ : ∀ t : ℝ, r₁ (f + t • v) = r₁ f + t * (r₁ (f + v) - r₁ f))
    (hr₂ : ∀ t : ℝ, r₂ (f + t • v) = r₂ f + t * (r₂ (f + v) - r₂ f))
    (hK : ∀ t ∈ Ioo (0 : ℝ) 1, K (e + t • u) (f + t • v) = K (e + u) (f + v) / t ^ 3)
    (hK0 : K (e + u) (f + v) ≠ 0)
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1,
      |(s₁ (e + t • u) * r₁ (f + t • v) - s₂ (e + t • u) * r₂ (f + t • v)) *
        K (e + t • u) (f + t • v)| ≤ M) :
    s₁ (e + u) * r₁ (f + v) = s₂ (e + u) * r₂ (f + v) := by
  set α₁ := s₁ e; set β₁ := s₁ (e + u) - s₁ e; set γ₁ := r₁ f; set δ₁ := r₁ (f + v) - r₁ f
  set α₂ := s₂ e; set β₂ := s₂ (e + u) - s₂ e; set γ₂ := r₂ f; set δ₂ := r₂ (f + v) - r₂ f
  set k := K (e + u) (f + v)
  have hk : 0 < |k| := abs_pos.2 hK0
  obtain ⟨h0, h1, h2⟩ := quadratic_eq_zero_of_cubic_bound
    (c₀ := α₁ * γ₁ - α₂ * γ₂) (c₁ := α₁ * δ₁ + β₁ * γ₁ - (α₂ * δ₂ + β₂ * γ₂))
    (c₂ := β₁ * δ₁ - β₂ * δ₂) (M := M / |k|) fun t ht => by
    have h := hb t ht
    rw [hK t ht, hs₁, hr₁, hs₂, hr₂] at h
    have ht3 : 0 < t ^ 3 := pow_pos ht.1 3
    have e : (α₁ + t * β₁) * (γ₁ + t * δ₁) - (α₂ + t * β₂) * (γ₂ + t * δ₂) =
        α₁ * γ₁ - α₂ * γ₂ + (α₁ * δ₁ + β₁ * γ₁ - (α₂ * δ₂ + β₂ * γ₂)) * t +
          (β₁ * δ₁ - β₂ * δ₂) * t ^ 2 := by ring
    rw [e, abs_mul, abs_div, abs_of_pos ht3] at h
    rw [mul_div_assoc', div_le_iff₀ ht3] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    linarith
  have eu : s₁ (e + u) = α₁ + β₁ := by simp [α₁, β₁]
  have ev : r₁ (f + v) = γ₁ + δ₁ := by simp [γ₁, δ₁]
  have fu : s₂ (e + u) = α₂ + β₂ := by simp [α₂, β₂]
  have fv : r₂ (f + v) = γ₂ + δ₂ := by simp [γ₂, δ₂]
  rw [eu, ev, fu, fv]
  linear_combination h0 + h1 + h2

end StepC

/-! ## S5: the product identity forces equal layers -/

section S5

variable {L σ m A : ℝ}

theorem isBoxBdryPoint_of_face (hL : 0 < L) {p : R3} (i : Fin 3) (hpi : p i = L / 2)
    (hp : ∀ j, j ≠ i → |p j| < L / 2) : IsBoxBdryPoint L p := by
  refine ⟨fun k => ?_, i, by rw [hpi, abs_of_pos (half_pos hL)]⟩
  by_cases hk : k = i
  · subst hk; rw [hpi, abs_of_pos (half_pos hL)]
  · exact (hp k hk).le

/-- The edge point `(L/2, L/2, 0)` is a boundary point. -/
theorem isBoxBdryPoint_edge (hL : 0 < L) : IsBoxBdryPoint L !₂[L / 2, L / 2, 0] := by
  have h2 : 0 < L / 2 := half_pos hL
  refine ⟨fun k => ?_, 0, by simp [abs_of_pos h2]⟩
  fin_cases k <;> simp [abs_of_pos h2, h2.le]

/-- On a boundary point an affine layer is its affine function. -/
theorem affineLayer_eq_affineFn {γ s : R3 → ℝ} {a : ℝ} {l : Fin 3 → ℝ}
    (h : AffineLayer L σ m A γ s a l) (hσL : σ ≤ L / 2) {x : R3} (hx : IsBoxBdryPoint L x) :
    s x = affineFn a l x := by
  have e := supNorm3_of_bdry hx
  exact h.eq x (e ▸ hσL) e.le

/-- **S5.** Let `U_D` meet the open face `{x₀ = L/2}` and `U_N` the open face `{x₁ = L/2}`. If two
affine layers satisfy `s₁(x) s₁(y) = s₂(x) s₂(y)` for boundary points `x ∈ U_D`, `y ∈ U_N`, then
they are the same affine function: `a₁ = a₂` and `l₁ = l₂`. -/
theorem layers_eq_of_product_eq (hL : 0 < L) (hm : 0 < m) (hσL : σ ≤ L / 2)
    {γ₁ γ₂ s₁ s₂ : R3 → ℝ} {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
    (h₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁) (h₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂)
    {U_D U_N : Set R3} (hUD : IsOpen U_D) (hUN : IsOpen U_N) {p q : R3} (hpD : p ∈ U_D)
    (hqN : q ∈ U_N) (hp0 : p 0 = L / 2) (hp : ∀ j, j ≠ 0 → |p j| < L / 2)
    (hq1 : q 1 = L / 2) (hq : ∀ j, j ≠ 1 → |q j| < L / 2)
    (hP : ∀ x ∈ U_D, ∀ y ∈ U_N, IsBoxBdryPoint L x → IsBoxBdryPoint L y →
      s₁ x * s₁ y = s₂ x * s₂ y) :
    a₁ = a₂ ∧ l₁ = l₂ := by
  have hpb := isBoxBdryPoint_of_face hL 0 hp0 hp
  have hqb := isBoxBdryPoint_of_face hL 1 hq1 hq
  have pos₁ : ∀ x, 0 < s₁ x := fun x => hm.trans_le (h₁.bnd x).1
  have pos₂ : ∀ x, 0 < s₂ x := fun x => hm.trans_le (h₂.bnd x).1
  set κ := s₂ q / s₁ q with hκ
  have hκ0 : 0 < κ := div_pos (pos₂ q) (pos₁ q)
  have hpos : 0 < affineFn a₂ l₂ !₂[L / 2, L / 2, 0] := by
    rw [← affineLayer_eq_affineFn h₂ hσL (isBoxBdryPoint_edge hL)]; exact pos₂ _
  have hD : ∀ x ∈ U_D, IsBoxBdryPoint L x → affineFn a₁ l₁ x = κ * affineFn a₂ l₂ x := by
    intro x hx hxb
    rw [← affineLayer_eq_affineFn h₁ hσL hxb, ← affineLayer_eq_affineFn h₂ hσL hxb, hκ]
    have e := hP x hx q hqN hxb hqb
    have := (pos₁ q).ne'
    field_simp
    linarith
  have hN : ∀ y ∈ U_N, IsBoxBdryPoint L y → affineFn a₁ l₁ y = affineFn a₂ l₂ y / κ := by
    intro y hy hyb
    rw [← affineLayer_eq_affineFn h₁ hσL hyb, ← affineLayer_eq_affineFn h₂ hσL hyb, hκ]
    have e1 := hP p hpD y hy hpb hyb
    have e2 := hP p hpD q hqN hpb hqb
    have key : s₂ p * (s₁ y * s₂ q - s₂ y * s₁ q) = 0 := by
      linear_combination (-s₁ y) * e2 + s₁ q * e1
    have k2 : s₁ y * s₂ q = s₂ y * s₁ q := by
      have := (mul_eq_zero.1 key).resolve_left (pos₂ p).ne'
      linarith
    have := (pos₁ q).ne'
    have := (pos₂ q).ne'
    field_simp
    linarith
  obtain ⟨-, ha, hl⟩ := adjacent_face_ratio_gauge_trivial hκ0 hpos hUD hUN hpD hqN hp0 hp hq1 hq
    hD hN
  exact ⟨ha, hl⟩

end S5

/-! ## Steps C + S5 at the real edge kernel -/

section Edge

variable {L σ m A : ℝ}

theorem affineFn_add_smul (a : ℝ) (l : Fin 3 → ℝ) (p q : R3) (t : ℝ) :
    affineFn a l (p + t • q) = affineFn a l p + t * ∑ j, l j * q j := by
  have e : ∑ j, l j * (p j + t * q j) = ∑ j, l j * p j + t * ∑ j, l j * q j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [affineFn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e]
  ring

theorem affineFn_add (a : ℝ) (l : Fin 3 → ℝ) (p q : R3) :
    affineFn a l (p + q) = affineFn a l p + ∑ j, l j * q j := by
  simpa using affineFn_add_smul a l p q 1

/-- **Step C at the edge kernel.** If `|P · kerN|` is bounded by `M` on the face points within `ρ`
of the edge point `(L/2, L/2, z)` and off the edge, `P(x, w) = s₁(x)s₁(w) − s₂(x)s₂(w)` for two
affine functions, then `P = 0` there. -/
theorem product_eq_of_edge_bound {a₁ a₂ z ρ M : ℝ} {l₁ l₂ : Fin 3 → ℝ}
    (hb : ∀ y w : ℝ × ℝ, y.1 < L / 2 → w.1 < L / 2 → dist y (L / 2, z) < ρ →
      dist w (L / 2, z) < ρ →
      |(affineFn a₁ l₁ (xN L y) * affineFn a₁ l₁ (facePt (L / 2) w) -
          affineFn a₂ l₂ (xN L y) * affineFn a₂ l₂ (facePt (L / 2) w)) *
        kerN (L / 2) (L / 2) 0 (xN L y) w| ≤ M)
    {y w : ℝ × ℝ} (hy : y.1 < L / 2) (hw : w.1 < L / 2) (hdy : dist y (L / 2, z) < ρ)
    (hdw : dist w (L / 2, z) < ρ) :
    affineFn a₁ l₁ (xN L y) * affineFn a₁ l₁ (facePt (L / 2) w) =
      affineFn a₂ l₂ (xN L y) * affineFn a₂ l₂ (facePt (L / 2) w) := by
  set e : ℝ × ℝ := (L / 2, z) with he
  have hu : e + (y - e) = y := add_sub_cancel e y
  have hv : e + (w - e) = w := add_sub_cancel e w
  have rayN : ∀ (a : ℝ) (l : Fin 3 → ℝ) (u : ℝ × ℝ) (t : ℝ), affineFn a l (xN L (e + t • u)) =
      affineFn a l (xN L e) + t * (affineFn a l (xN L (e + u)) - affineFn a l (xN L e)) := by
    intro a l u t
    have h1 := xN_add_smul L t e u
    have h2 := xN_add_smul L 1 e u
    rw [one_smul, one_smul] at h2
    rw [h1, h2, affineFn_add_smul, affineFn_add]; ring
  have rayD : ∀ (a : ℝ) (l : Fin 3 → ℝ) (v : ℝ × ℝ) (t : ℝ),
      affineFn a l (facePt (L / 2) (e + t • v)) =
      affineFn a l (facePt (L / 2) e) + t * (affineFn a l (facePt (L / 2) (e + v)) -
        affineFn a l (facePt (L / 2) e)) := by
    intro a l v t
    have h1 := facePt_add_smul (L / 2) t e v
    have h2 := facePt_add_smul (L / 2) 1 e v
    rw [one_smul, one_smul] at h2
    rw [h1, h2, affineFn_add_smul, affineFn_add]; ring
  have key := product_eq_of_kernel_bound (fun y => affineFn a₁ l₁ (xN L y))
    (fun y => affineFn a₂ l₂ (xN L y)) (fun w => affineFn a₁ l₁ (facePt (L / 2) w))
    (fun w => affineFn a₂ l₂ (facePt (L / 2) w)) (fun y w => kerN (L / 2) (L / 2) 0 (xN L y) w)
    e (y - e) e (w - e) M (rayN a₁ l₁ _) (rayN a₂ l₂ _) (rayD a₁ l₁ _) (rayD a₂ l₂ _)
    (fun t ht => kerN_xN_scale L z _ _ ht.1)
    (by
      simp only [hu, hv]
      exact kerN_ne_zero (xN_zero L y) (by rw [xN_one]; exact hy) hw)
    (fun t ht => by
      have ht0 := ht.1
      have dt : ∀ u : ℝ × ℝ, dist (e + t • (u - e)) e = t * dist u e := fun u => by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
          dist_eq_norm]
      have c1 : ∀ u : ℝ × ℝ, u.1 < L / 2 → (e + t • (u - e)).1 < L / 2 := fun u hu1 => by
        simp only [he, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
        nlinarith
      refine hb _ _ (c1 y hy) (c1 w hw) ?_ ?_
      · rw [dt]; nlinarith [ht.2, dist_nonneg (x := y) (y := e)]
      · rw [dt]; nlinarith [ht.2, dist_nonneg (x := w) (y := e)])
  simpa only [hu, hv] using key

/-- A boundary point close to a point of the open face `{x i = L/2}` lies on that face. -/
theorem eq_half_of_bdry_near {x p : R3} {δ : ℝ} (i : Fin 3) (hx : IsBoxBdryPoint L x)
    (hd : dist x p < δ) (hpi : p i = L / 2) (hδL : δ < L) (hp : ∀ j, j ≠ i → |p j| + δ ≤ L / 2) :
    x i = L / 2 := by
  have hc : ∀ j, |x j - p j| < δ := fun j =>
    lt_of_le_of_lt (by
      rw [dist_eq_norm, ← Real.norm_eq_abs, ← PiLp.sub_apply]
      exact PiLp.norm_apply_le (x - p) j) hd
  obtain ⟨hxb, k, hk⟩ := hx
  by_cases hki : k = i
  · subst hki
    have := hc k
    rcases abs_eq (by linarith [abs_nonneg (x k)] : (0 : ℝ) ≤ L / 2) |>.1 hk with h | h
    · exact h
    · rw [abs_lt] at this; linarith
  · have h1 := hc k
    have h2 := hp k hki
    have : |x k| < L / 2 := by
      calc |x k| = |(x k - p k) + p k| := by ring_nf
        _ ≤ |x k - p k| + |p k| := abs_add_le _ _
        _ < L / 2 := by linarith
    linarith

/-- **Steps C + S5.** A bound `|P · kerN| ≤ M` near an edge point `(L/2, L/2, z)` with
`|z| < L/2` forces the two affine layers to coincide. -/
theorem layers_eq_of_edge_bound (hL : 0 < L) (hm : 0 < m) (hσL : σ ≤ L / 2)
    {γ₁ γ₂ s₁ s₂ : R3 → ℝ} {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
    (h₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁) (h₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂)
    {z ρ M : ℝ} (hρ : 0 < ρ) (hρz : ρ ≤ L / 2 - |z|)
    (hb : ∀ y w : ℝ × ℝ, y.1 < L / 2 → w.1 < L / 2 → dist y (L / 2, z) < ρ →
      dist w (L / 2, z) < ρ →
      |(affineFn a₁ l₁ (xN L y) * affineFn a₁ l₁ (facePt (L / 2) w) -
          affineFn a₂ l₂ (xN L y) * affineFn a₂ l₂ (facePt (L / 2) w)) *
        kerN (L / 2) (L / 2) 0 (xN L y) w| ≤ M) :
    a₁ = a₂ ∧ l₁ = l₂ := by
  have hz := abs_nonneg z
  set y₀ : ℝ × ℝ := (L / 2 - ρ / 4, z)
  set p := xN L y₀
  set q := facePt (L / 2) y₀
  have hy₀ : |L / 2 - ρ / 4| = L / 2 - ρ / 4 := abs_of_pos (by linarith)
  have hp1 : p 1 = L / 2 - ρ / 4 := by simp [p, y₀]
  have hp2 : p 2 = z := by simp [p, y₀]
  have hq0 : q 0 = L / 2 - ρ / 4 := by simp [q, y₀]
  have hq2 : q 2 = z := by simp [q, y₀]
  have hpj : ∀ j, j ≠ 0 → |p j| + ρ / 8 ≤ L / 2 := fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · simp only [Fin.mk_one, Fin.isValue]; rw [hp1, hy₀]; linarith
    · simp only [Fin.reduceFinMk, Fin.isValue]; rw [hp2]; linarith
  have hqj : ∀ j, j ≠ 1 → |q j| + ρ / 8 ≤ L / 2 := fun j hj => by
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue]; rw [hq0, hy₀]; linarith
    · exact absurd rfl hj
    · simp only [Fin.reduceFinMk, Fin.isValue]; rw [hq2]; linarith
  have hρL : ρ / 8 < L := by linarith
  have hc : ∀ (x r : R3) (j : Fin 3), dist x r < ρ / 8 → |x j - r j| < ρ / 8 := fun x r j h =>
    lt_of_le_of_lt (by
      rw [dist_eq_norm, ← Real.norm_eq_abs, ← PiLp.sub_apply]
      exact PiLp.norm_apply_le (x - r) j) h
  refine layers_eq_of_product_eq (U_D := ball p (ρ / 8)) (U_N := ball q (ρ / 8)) (p := p)
    (q := q) hL hm hσL h₁ h₂ isOpen_ball isOpen_ball
    (mem_ball_self (by positivity)) (mem_ball_self (by positivity)) (xN_zero L y₀)
    (fun j hj => by linarith [hpj j hj]) (facePt_one _ _)
    (fun j hj => by linarith [hqj j hj]) ?_
  intro x hx w hw hxb hwb
  have hx0 := eq_half_of_bdry_near 0 hxb hx (xN_zero L y₀) hρL hpj
  have hw1 := eq_half_of_bdry_near 1 hwb hw (facePt_one _ _) hρL hqj
  have ex : x = xN L (x 1, x 2) := by ext i; fin_cases i <;> simp [hx0]
  have ew : w = facePt (L / 2) (w 0, w 2) := by ext i; fin_cases i <;> simp [hw1]
  have x1 := hc x p 1 hx; have x2 := hc x p 2 hx
  have w0 := hc w q 0 hw; have w2 := hc w q 2 hw
  rw [hp1] at x1; rw [hp2] at x2; rw [hq0] at w0; rw [hq2] at w2
  rw [abs_lt] at x1 x2 w0 w2
  have dy : dist ((x 1, x 2) : ℝ × ℝ) (L / 2, z) < ρ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (by rw [abs_lt]; constructor <;> linarith)
      (by rw [abs_lt]; constructor <;> linarith)
  have dw : dist ((w 0, w 2) : ℝ × ℝ) (L / 2, z) < ρ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (by rw [abs_lt]; constructor <;> linarith)
      (by rw [abs_lt]; constructor <;> linarith)
  rw [affineLayer_eq_affineFn h₁ hσL hxb, affineLayer_eq_affineFn h₁ hσL hwb,
    affineLayer_eq_affineFn h₂ hσL hxb,
    affineLayer_eq_affineFn h₂ hσL hwb, ex, ew]
  exact product_eq_of_edge_bound hb (by simp only; linarith) (by simp only; linarith) dy dw

end Edge

/-! ## S6: equal layers and exact patch data give equal conductivities -/

section S6

variable {L σ m A c C : ℝ}

/-- `η ^ τ → 0` as `η → 0⁺` for `τ > 0`. -/
theorem tendsto_rpow_nhdsGT_zero {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun η : ℝ => η ^ τ) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 τ (Or.inr hτ.le)).tendsto
  rw [Real.zero_rpow hτ.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **S6, first half.** Two conductivities with the same affine layer (`a₁ = a₂`, `l₁ = l₂`) and
exact data for inputs on `V_D` and outputs on `V_N` have the same full data: the DtN gap vanishes
for all `C²` inputs and outputs on the whole boundary. (`full_data_of_patches` with `η → 0`.) -/
theorem dtnGap_eq_zero_of_layers_eq (hL : 0 < L) (hc : 0 < c) (hcC : c ≤ C) (hm : 0 < m)
    (hA : 0 < A) (hσ0 : 0 < σ) (hσL : σ < L / 2) {V_D V_N : Set R3}
    (hVD : IsOpen V_D) (hVN : IsOpen V_N) (hD : ∃ q ∈ V_D, IsBoxBdryPoint L q)
    (hN : ∃ p ∈ V_N, IsBoxBdryPoint L p) {γ₁ γ₂ s₁ s₂ : R3 → ℝ} (hγ₁ : Continuous γ₁)
    (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C) (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
    {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ} (h₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁)
    (h₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂) (ha : a₁ = a₂) (hl : l₁ = l₂)
    (hdata : LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
      (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) V_D V_N 0)
    (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) :
    dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ (embH1 L hL g (hg.of_le (by norm_num)))
      (embH1 L hL h (hh.of_le (by norm_num))) = 0 := by
  obtain ⟨K, τ, hK, hτ, H⟩ := full_data_of_patches hL hc hcC hm hA hσ0 hσL hVD hVN hD hN
  set N := ‖embH1 L hL g (hg.of_le (by norm_num))‖ * ‖embH1 L hL h (hh.of_le (by norm_num))‖
  have hcl : ∀ η : ℝ, 0 < η → LayersClose L σ η s₁ s₂ l₁ l₂ := fun η hη => by
    refine ⟨fun x hx1 hx2 => ?_, fun j => by simp [hl, hη.le]⟩
    rw [h₁.eq x hx1 hx2.le, h₂.eq x hx1 hx2.le, ha, hl, sub_self, abs_zero]
    exact hη.le
  have hlim : Tendsto (fun η : ℝ => K * η ^ τ * N) (𝓝[>] 0) (𝓝 0) := by
    have := ((tendsto_rpow_nhdsGT_zero hτ).const_mul K).mul_const N
    simpa using this
  refine abs_nonpos_iff.1 (ge_of_tendsto hlim ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with η hη
  exact H γ₁ γ₂ s₁ s₂ hγ₁ hγ₂ hb₁ hb₂ a₁ a₂ l₁ l₂ h₁ h₂ η hη.1 hη.2.le (hcl η hη.1)
    (localDtNClose_le hdata hη.1.le) g h hg hh

/-- Zero DtN gap for all `C²` data is exact data on the whole boundary. -/
theorem localDtNClose_univ_of_gap {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {γ₁ γ₂ : R3 → ℝ}
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hb₁ : ∀ x, c ≤ γ₁ x ∧ γ₁ x ≤ C)
    (hb₂ : ∀ x, c ≤ γ₂ x ∧ γ₂ x ≤ C)
    (H : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      dtnGap hL hc hγ₁ hγ₂ hb₁ hb₂ (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num))) = 0) :
    LocalDtNClose hL hc (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hb₁)
      (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hb₂) univ univ 0 := by
  intro g h hg hh _ _
  have e := H g h (hg.of_le (by simp)) (hh.of_le (by simp))
  unfold dtnGap at e
  rw [e, abs_zero, zero_mul, zero_mul]

/-- The boundary point `(L/2, 0, 0)`. -/
theorem isBoxBdryPoint_single (hL : 0 < L) :
    IsBoxBdryPoint L (EuclideanSpace.single (0 : Fin 3) (L / 2)) := by
  refine ⟨fun k => ?_, 0, by simp [abs_of_pos (half_pos hL)]⟩
  by_cases hk : k = 0
  · subst hk; simp [abs_of_pos (half_pos hL)]
  · simp [hk, (half_pos hL).le]

/-- **S6.** Equal affine layers and exact data on the two patches give `γ₁ = γ₂` on the closed
box, for conductivities in the a-priori class of rung 8. -/
theorem eq_of_layers_eq {R Λ M β N α S_H : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c)
    (hcC : c ≤ C) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 < β) (hβ1 : β ≤ 1) (hN0 : 0 ≤ N) (hα : 0 < α)
    (hm : 0 < m) (hA : 0 < A) (hσ0 : 0 < σ) (hσL : σ < L / 2) {V_D V_N : Set R3}
    (hVD : IsOpen V_D) (hVN : IsOpen V_N) (hD : ∃ q ∈ V_D, IsBoxBdryPoint L q)
    (hN : ∃ p ∈ V_N, IsBoxBdryPoint L p) {γ₁ γ₂ s₁ s₂ : R3 → ℝ}
    (hc₁ : AffineAprioriClass L R c C Λ M β N α S_H γ₁)
    (hc₂ : AffineAprioriClass L R c C Λ M β N α S_H γ₂)
    {a₁ a₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ} (h₁ : AffineLayer L σ m A γ₁ s₁ a₁ l₁)
    (h₂ : AffineLayer L σ m A γ₂ s₂ a₂ l₂) (ha : a₁ = a₂) (hl : l₁ = l₂)
    (hdata : LocalDtNClose hL hc (continuous_isoMat3 hc₁.contDiff.continuous)
      (isAnisoElliptic_isoMat3 hc₁.bnd) (continuous_isoMat3 hc₂.contDiff.continuous)
      (isAnisoElliptic_isoMat3 hc₂.bnd) V_D V_N 0) :
    ∀ x ∈ closedBox L, γ₁ x = γ₂ x := by
  have H := dtnGap_eq_zero_of_layers_eq hL hc hcC hm hA hσ0 hσL hVD hVN hD hN
    hc₁.contDiff.continuous hc₂.contDiff.continuous hc₁.bnd hc₂.bnd h₁ h₂ ha hl hdata
  exact eq_of_overlapping_patches (S_H := S_H) hL hRL hc hcC hΛ hM hβ hβ1 hN0 hα isOpen_univ
    isOpen_univ (mem_univ _) (mem_univ _) (isBoxBdryPoint_single hL) hc₁ hc₂
    (localDtNClose_univ_of_gap hL hc _ _ _ _ H)

end S6

end MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D
