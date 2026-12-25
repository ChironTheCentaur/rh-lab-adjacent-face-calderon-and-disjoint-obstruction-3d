/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module
public import MathlibExt.Analysis.Scattering.WeakDtNPairingContinuity3D
public import MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D

/-!
# The Laplace DtN map near a right-angle edge (AH106a adjacent-face Calderón, piece P3)

PARTIAL. This file collects the steps of P3 as they are proved.

* `abs_weakAnisoDtNPairing_sub_le_of_trace`: replacing Dirichlet data `G` by smooth data `u` whose
  trace differs from `G`'s by the trace of `Φ` changes the pairing by at most `K ‖Φ‖_{H¹} ‖H‖_{H¹}`.
* `norm_embH1_sq_le`: `‖Φ‖²_{H¹(Q_L)} ≤ |Q_L| (M₀² + 3 M₁²)` from pointwise bounds `|Φ| ≤ M₀`,
  `|∂ᵢΦ| ≤ M₁` on the cube.
* Step 3b (section `Interior`): `integral_mul_lapR_liftS_eq_zero` (the first interior term vanishes
  when `ψ ≡ 1` near the test's support), `exists_abs_lapR_liftS_le` (`|Δ lift_s| ≤ M ‖g‖_{L¹}` on the
  cube, uniformly in `s ∈ (0, 1]`), `abs_interior_le` (a-priori estimate + Poincaré) and
  `exists_abs_interior_liftS_le` (second interior term `≤ K ‖g‖_{L¹} ‖Δh‖_{L²(Q)}`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.EdgeDtNKernel3D

open MeasureTheory Filter Topology
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.WeakDtNPairingContinuity3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open scoped RealInnerProductSpace

section Generic

variable {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {A : AnisoMatR 3}
  (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j)) (hE : IsAnisoElliptic c_min C_max A)

/-- **Data replacement**: if `u - Φ` and `G` have the same trace on `∂Q_L`, the pairings of `G`
and `u` differ by at most `C_max (C_max / c_min) ‖Φ‖ ‖H‖`. -/
theorem abs_weakAnisoDtNPairing_sub_le_of_trace {u Φ G : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ}
    (hu : ContDiff ℝ 2 u) (hΦ : ContDiff ℝ 2 Φ) (hG : ContDiff ℝ 2 G)
    (htr : HasSameBdryTraceR L (u - Φ) G) (H : H1Box3 L) :
    |weakAnisoDtNPairing hL hc_min hA hE (embH1 L hL G (hG.of_le (by norm_num))) H -
        weakAnisoDtNPairing hL hc_min hA hE (embH1 L hL u (hu.of_le (by norm_num))) H| ≤
      C_max * (C_max / c_min) * ‖embH1 L hL Φ (hΦ.of_le (by norm_num))‖ * ‖H‖ := by
  have hmem := embH1_sub_mem_H10Box3_of_sameBdryTrace hL (hu.sub hΦ) hG htr
  have e1 := weakAnisoDtNPairing_congr_trace hL hc_min hA hE (h₁ := H) (h₂ := H) hmem
    (by simp)
  have e2 : embH1 L hL (fun x => u x - Φ x) (((hu.sub hΦ).of_le (by norm_num))) =
      embH1 L hL u (hu.of_le (by norm_num)) - embH1 L hL Φ (hΦ.of_le (by norm_num)) :=
    embH1_sub hL _ _
  rw [e2, weakAnisoDtNPairing_sub_left] at e1
  rw [← e1, sub_sub_cancel_left, abs_neg]
  exact abs_weakAnisoDtNPairing_le hL hc_min hA hE _ _

/-- **`H¹` norm from pointwise bounds** on the cube. -/
theorem norm_embH1_sq_le {Φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) {M₀ M₁ : ℝ}
    (h0 : ∀ x ∈ boxSetND b3 L, |Φ x| ≤ M₀) (h1 : ∀ x ∈ boxSetND b3 L, ∀ i, |gradVec Φ x i| ≤ M₁) :
    ‖embH1 L hL Φ hΦ‖ ^ 2 ≤ (μBox3 L).real Set.univ * (M₀ ^ 2 + 3 * M₁ ^ 2) := by
  rw [h1_norm_sq_eq, h1ValNormSq_embH1, h1GradNormSq_embH1]
  have hm := measurableSet_boxSetND b3 L
  have hpt : ∀ x ∈ boxSetND b3 L, (Φ x) ^ 2 + ∑ i : Fin 3, (gradVec Φ x i) ^ 2 ≤
      M₀ ^ 2 + 3 * M₁ ^ 2 := by
    intro x hx
    have a0 : (Φ x) ^ 2 ≤ M₀ ^ 2 := sq_le_sq' (abs_le.1 (h0 x hx)).1 (abs_le.1 (h0 x hx)).2
    have ai : ∀ i, (gradVec Φ x i) ^ 2 ≤ M₁ ^ 2 := fun i =>
      sq_le_sq' (abs_le.1 (h1 x hx i)).1 (abs_le.1 (h1 x hx i)).2
    rw [Fin.sum_univ_three]
    linarith [ai 0, ai 1, ai 2]
  have hc0 : Continuous fun x => (Φ x) ^ 2 := hΦ.continuous.pow 2
  have hc1 : Continuous fun x => ∑ i : Fin 3, (gradVec Φ x i) ^ 2 := by
    exact continuous_finsetSum _ fun i _ => (continuous_gradVec_coord_h1 hΦ i).pow 2
  have hi0 : IntegrableOn (fun x => (Φ x) ^ 2) (boxSetND b3 L) :=
    (hc0.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have hi1 : IntegrableOn (fun x => ∑ i : Fin 3, (gradVec Φ x i) ^ 2) (boxSetND b3 L) :=
    (hc1.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  rw [← integral_add hi0 hi1]
  calc ∫ x in boxSetND b3 L, ((Φ x) ^ 2 + ∑ i : Fin 3, (gradVec Φ x i) ^ 2)
      ≤ ∫ _ in boxSetND b3 L, (M₀ ^ 2 + 3 * M₁ ^ 2) :=
        setIntegral_mono_on (hi0.add hi1) (integrableOn_const (by
          have h := measure_lt_top (μBox3 L) Set.univ
          rw [Measure.restrict_apply_univ] at h
          exact h.ne)) hm hpt
    _ = (μBox3 L).real Set.univ * (M₀ ^ 2 + 3 * M₁ ^ 2) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Measure.real,
          Measure.restrict_apply_univ]

end Generic

section Face

open MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D

/-- The face convolution `P_s * f`. -/
def faceConv (s : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ u, poisson2 s u * f (p - u)

theorem faceConv_eq_convolution (s : ℝ) (f : ℝ × ℝ → ℝ) :
    faceConv s f = convolution (poisson2 s) f (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext p; rw [convolution_mul]; rfl

theorem contDiff_faceConv {s : ℝ} (hs : 0 < s) {f : ℝ × ℝ → ℝ} (hfc : HasCompactSupport f)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (faceConv s f) := by
  rw [faceConv_eq_convolution]
  exact hfc.contDiff_convolution_right _ (integrable_poisson2 hs).locallyIntegrable hf

/-- A uniform error modulus for `P_s * f → 2π f`, for `C¹` compactly supported `f`. -/
theorem exists_faceConv_err {f : ℝ × ℝ → ℝ} (hfc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ s, 0 < s → ∀ p, |faceConv s f p - 2 * Real.pi * f p| ≤ ε s := by
  obtain ⟨K, hK⟩ := hf.lipschitzWith_of_hasCompactSupport hfc one_ne_zero
  obtain ⟨M, hM⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hM' : ∀ w, |f w| ≤ M := fun w => by simpa [Real.norm_eq_abs] using hM w
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
  exact ⟨_, tendsto_poisson2_err hM0 K, fun s hs p => abs_poisson2_conv_sub_le hK hM' p hs⟩

/-- The face reflection as a continuous affine map: linear part `(v₁, v₂) ↦ (-v₁, v₂)`. -/
def reflLin : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem hasFDerivAt_faceReflect (c : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (faceReflect c) reflLin p := by
  have : faceReflect c = fun q => reflLin q + (2 * c, 0) := by
    funext q; simp [faceReflect, reflLin, sub_eq_neg_add]
  rw [this]
  exact reflLin.hasFDerivAt.add_const _

/-- The trace error on the Dirichlet face: `e_s = (P_s*g − (P_s*g)∘ρ)/2π − (g − g∘ρ)`. -/
def faceErr (s c : ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (faceConv s g p - faceConv s g (faceReflect c p)) / (2 * Real.pi) -
    (g p - g (faceReflect c p))

theorem exists_faceErr_bound {g : ℝ × ℝ → ℝ} (hgc : HasCompactSupport g) (hg : ContDiff ℝ 1 g)
    (c : ℝ) : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ s, 0 < s → ∀ p, |faceErr s c g p| ≤ ε s := by
  obtain ⟨ε, hε, hb⟩ := exists_faceConv_err hgc hg
  refine ⟨fun s => (ε s + ε s) / (2 * Real.pi), by simpa using (hε.add hε).div_const _,
    fun s hs p => ?_⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  have e : faceErr s c g p = ((faceConv s g p - 2 * Real.pi * g p) -
      (faceConv s g (faceReflect c p) - 2 * Real.pi * g (faceReflect c p))) / (2 * Real.pi) := by
    unfold faceErr; field_simp; ring
  rw [e, abs_div, abs_of_pos hpi]
  show _ ≤ (ε s + ε s) / (2 * Real.pi)
  gcongr
  exact (abs_sub _ _).trans (add_le_add (hb s hs p) (hb s hs _))

theorem fderiv_faceErr_apply {s : ℝ} (hs : 0 < s) {g : ℝ × ℝ → ℝ} (hgc : HasCompactSupport g)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ (faceErr s c g) p v =
      (faceConv s (fun q => fderiv ℝ g q v) p -
          faceConv s (fun q => fderiv ℝ g q (reflLin v)) (faceReflect c p)) / (2 * Real.pi) -
        (fderiv ℝ g p v - fderiv ℝ g (faceReflect c p) (reflLin v)) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
  have hdc : Differentiable ℝ (faceConv s g) :=
    (contDiff_faceConv hs hgc hg).differentiable (by simp)
  have hdg : Differentiable ℝ g := hg1.differentiable one_ne_zero
  have hρ := hasFDerivAt_faceReflect c p
  have h1 := (hdc p).hasFDerivAt
  have h2 := (hdc (faceReflect c p)).hasFDerivAt.comp p hρ
  have h3 := (hdg p).hasFDerivAt
  have h4 := (hdg (faceReflect c p)).hasFDerivAt.comp p hρ
  have hfe : faceErr s c g = fun q => (2 * Real.pi)⁻¹ * (faceConv s g q -
      faceConv s g (faceReflect c q)) - (g q - g (faceReflect c q)) := by
    funext q; unfold faceErr; rw [div_eq_inv_mul]
  have h : HasFDerivAt (faceErr s c g)
      ((2 * Real.pi)⁻¹ • (fderiv ℝ (faceConv s g) p -
          (fderiv ℝ (faceConv s g) (faceReflect c p)).comp reflLin) -
        (fderiv ℝ g p - (fderiv ℝ g (faceReflect c p)).comp reflLin)) p := by
    rw [hfe]
    exact (((h1.sub h2).const_mul (2 * Real.pi)⁻¹)).sub (h3.sub h4)
  rw [h.fderiv]
  have e1 : ∀ q w, fderiv ℝ (faceConv s g) q w = faceConv s (fun q => fderiv ℝ g q w) q :=
    fun q w => fderiv_poisson2_conv_apply hs hgc hg1 q w
  simp [e1, ContinuousLinearMap.comp_apply, div_eq_mul_inv]
  ring

theorem exists_fderiv_faceErr_bound {g : ℝ × ℝ → ℝ} (hgc : HasCompactSupport g)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℝ) (v : ℝ × ℝ) : ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ s, 0 < s → ∀ p, |fderiv ℝ (faceErr s c g) p v| ≤ ε s := by
  have hD : ∀ w, HasCompactSupport (fun q => fderiv ℝ g q w) ∧
      ContDiff ℝ 1 (fun q => fderiv ℝ g q w) := fun w =>
    ⟨hgc.fderiv_apply (𝕜 := ℝ) w,
      ((hg.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const)⟩
  obtain ⟨ε₁, hε₁, hb₁⟩ := exists_faceConv_err (hD v).1 (hD v).2
  obtain ⟨ε₂, hε₂, hb₂⟩ := exists_faceConv_err (hD (reflLin v)).1 (hD (reflLin v)).2
  refine ⟨fun s => (ε₁ s + ε₂ s) / (2 * Real.pi), by simpa using (hε₁.add hε₂).div_const _,
    fun s hs p => ?_⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [fderiv_faceErr_apply hs hgc hg]
  set A := faceConv s (fun q => fderiv ℝ g q v) p
  set B := faceConv s (fun q => fderiv ℝ g q (reflLin v)) (faceReflect c p)
  have e : (A - B) / (2 * Real.pi) - (fderiv ℝ g p v - fderiv ℝ g (faceReflect c p) (reflLin v)) =
      ((A - 2 * Real.pi * fderiv ℝ g p v) -
        (B - 2 * Real.pi * fderiv ℝ g (faceReflect c p) (reflLin v))) / (2 * Real.pi) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hpi]
  show _ ≤ (ε₁ s + ε₂ s) / (2 * Real.pi)
  gcongr
  exact (abs_sub _ _).trans (add_le_add (hb₁ s hs p) (hb₂ s hs _))

end Face

section Lift

open MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D
open MathlibExt.Analysis.Scattering.EdgeDipoleImages3D

/-- Face coordinates `(x₀, x₂)` of a point of `ℝ³` (the Dirichlet face is `{x₁ = b}`). -/
def facePrL : R3 →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3))

@[simp] theorem facePrL_apply (x : R3) : facePrL x = (x 0, x 2) := rfl

/-- Smooth cut-off in `x₁`: `1` for `x₁ ≤ b + s/4`, `0` for `x₁ ≥ b + s/2`. -/
def cutS (b s : ℝ) (x : R3) : ℝ := Real.smoothTransition ((b + s / 2 - x 1) / (s / 4))

theorem contDiff_cutS (b s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutS b s) := by
  unfold cutS
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem cutS_eq_one {b s : ℝ} (hs : 0 < s) {x : R3} (hx : x 1 ≤ b + s / 4) : cutS b s x = 1 := by
  unfold cutS
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by positivity)]; linarith

theorem cutS_eq_zero {b s : ℝ} (hs : 0 < s) {x : R3} (hx : b + s / 2 ≤ x 1) :
    cutS b s x = 0 := by
  unfold cutS
  refine Real.smoothTransition.zero_of_nonpos ?_
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem tsupport_cutS {b s : ℝ} (hs : 0 < s) : ∀ x ∈ tsupport (cutS b s), x 1 < b + s := by
  have hsub : tsupport (cutS b s) ⊆ {x : R3 | x 1 ≤ b + s / 2} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_le (by fun_prop) continuous_const)
    by_contra h
    exact hx (cutS_eq_zero hs (le_of_lt (not_le.1 h)))
  intro x hx
  have := hsub hx
  simp only [Set.mem_ofPred_eq] at this
  linarith

theorem cutS_eventuallyEq_one {b s : ℝ} (hs : 0 < s) {x : R3} (hx : x 1 < b + s / 4) :
    cutS b s =ᶠ[𝓝 x] fun _ => 1 := by
  have : ∀ᶠ y in 𝓝 x, y 1 < b + s / 4 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hx
  exact this.mono fun y hy => cutS_eq_one hs hy.le

/-- The approximate lift: cut-off times the edge Poisson integral, normalised by `2π`. -/
def liftS (c b s : ℝ) (g : ℝ × ℝ → ℝ) (ψ : R3 → ℝ) (x : R3) : ℝ :=
  ψ x * cutS b s x * edgePoisson c b s g x / (2 * Real.pi)

/-- The `H¹`-small correction: the face trace error extended constantly in `x₁`. -/
def errS (c b s : ℝ) (g : ℝ × ℝ → ℝ) (ψ : R3 → ℝ) (x : R3) : ℝ :=
  ψ x * cutS b s x * faceErr s c g (facePrL x)

/-- The Dirichlet datum `ψ · (g − g∘ρ)` on the face `{x₁ = b}`. -/
def edgeDatum (c : ℝ) (g : ℝ × ℝ → ℝ) (ψ : R3 → ℝ) (x : R3) : ℝ :=
  ψ x * (g (facePrL x) - g (faceReflect c (facePrL x)))

variable {c b s : ℝ} {g : ℝ × ℝ → ℝ} {ψ : R3 → ℝ}

theorem contDiff_faceErr (hs : 0 < s) (hgc : HasCompactSupport g) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (faceErr s c g) := by
  have hρ : ContDiff ℝ (⊤ : ℕ∞) (faceReflect c) := by unfold faceReflect; fun_prop
  have hc := contDiff_faceConv hs hgc hg
  unfold faceErr
  exact ((hc.sub (hc.comp hρ)).div_const _).sub (hg.sub (hg.comp hρ))

theorem contDiff_liftS (hs : 0 < s) (hgc : HasCompactSupport g) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) : ContDiff ℝ (⊤ : ℕ∞) (liftS c b s g ψ) := by
  have h := contDiff_cutoff_mul_edgePoisson (c := c) hg hgc (hψ.mul (contDiff_cutS b s))
    (fun x hx => tsupport_cutS hs x (tsupport_mul_subset_right hx))
  unfold liftS
  exact h.div_const _

theorem contDiff_errS (hs : 0 < s) (hgc : HasCompactSupport g) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) : ContDiff ℝ (⊤ : ℕ∞) (errS c b s g ψ) := by
  unfold errS
  exact (hψ.mul (contDiff_cutS b s)).mul ((contDiff_faceErr hs hgc hg).comp facePrL.contDiff)

theorem contDiff_edgeDatum (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (edgeDatum c g ψ) := by
  have hρ : ContDiff ℝ (⊤ : ℕ∞) (faceReflect c) := by unfold faceReflect; fun_prop
  unfold edgeDatum
  exact hψ.mul ((hg.comp facePrL.contDiff).sub (hg.comp (hρ.comp facePrL.contDiff)))

theorem faceReflect_of_fst_eq {p : ℝ × ℝ} (hp : p.1 = c) : faceReflect c p = p := by
  ext <;> simp [faceReflect, hp]; ring

theorem edgePoisson_eq_faceConv (hs : 0 < s) (hgc : HasCompactSupport g) (hg : Continuous g)
    {x : R3} (hx : x 1 = b) :
    edgePoisson c b s g x = faceConv s g (facePrL x) - faceConv s g (faceReflect c (facePrL x)) := by
  rw [edgePoisson_trace g hx]
  simp_rw [mul_sub]
  rw [integral_sub (integrable_mul_poisson2_sub hs hg hgc _)
    (integrable_mul_poisson2_sub hs hg hgc _), integral_mul_poisson2_sub,
    integral_mul_poisson2_sub]
  rfl

/-- On the Dirichlet face the lift minus the correction is exactly the datum. -/
theorem liftS_sub_errS_of_face (hs : 0 < s) (hgc : HasCompactSupport g) (hg : Continuous g)
    {x : R3} (hx : x 1 = b) : liftS c b s g ψ x - errS c b s g ψ x = edgeDatum c g ψ x := by
  have h1 : cutS b s x = 1 := cutS_eq_one hs (by rw [hx]; linarith)
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  unfold liftS errS edgeDatum faceErr
  rw [h1, edgePoisson_eq_faceConv hs hgc hg hx]
  field_simp
  ring

/-- On the Neumann face everything vanishes. -/
theorem liftS_sub_errS_of_neumann {x : R3} (hx : x 0 = c) :
    liftS c b s g ψ x - errS c b s g ψ x = edgeDatum c g ψ x := by
  have hp : faceReflect c (facePrL x) = facePrL x := faceReflect_of_fst_eq (by simp [hx])
  unfold liftS errS edgeDatum faceErr
  rw [edgePoisson_of_eq hx, hp]
  simp

theorem liftS_sub_errS_of_cutoff {x : R3} (hx : ψ x = 0) :
    liftS c b s g ψ x - errS c b s g ψ x = edgeDatum c g ψ x := by
  simp [liftS, errS, edgeDatum, hx]

theorem boxPoint_coord (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) (k : Fin 3) :
    boxPoint b3 j t y k = Fin.insertNth (α := fun _ => ℝ) j t y k := by
  have h := boxCoordEquiv_inner b3 (j.insertNth (α := fun _ => ℝ) t y) k
  rw [show ⟪b3 k, boxCoordEquiv b3 (j.insertNth (α := fun _ => ℝ) t y)⟫ =
    boxCoordEquiv b3 (j.insertNth (α := fun _ => ℝ) t y) k by
      simp [b3, EuclideanSpace.inner_single_left]] at h
  exact h

/-- **The traces agree**: on `∂Q_L` (Dirichlet face `{x₁ = L/2}`, Neumann face `{x₀ = L/2}`),
`liftS − errS` has the trace of the datum, provided the cut-off `ψ` vanishes on the other four
faces. -/
theorem hasSameBdryTrace_liftS_sub_errS {L : ℝ} (hs : 0 < s) (hgc : HasCompactSupport g)
    (hg : Continuous g)
    (hψ : ∀ x : R3, ψ x ≠ 0 → -L / 2 < x 0 ∧ -L / 2 < x 1 ∧ -L / 2 < x 2 ∧ x 2 < L / 2) :
    HasSameBdryTraceR L (liftS (L / 2) (L / 2) s g ψ - errS (L / 2) (L / 2) s g ψ)
      (edgeDatum (L / 2) g ψ) := by
  intro j y _
  have key : ∀ x : R3, (x 1 = L / 2 ∨ x 0 = L / 2 ∨ ψ x = 0) →
      (liftS (L / 2) (L / 2) s g ψ - errS (L / 2) (L / 2) s g ψ) x =
        edgeDatum (L / 2) g ψ x := by
    rintro x (h | h | h)
    · exact liftS_sub_errS_of_face hs hgc hg h
    · exact liftS_sub_errS_of_neumann h
    · exact liftS_sub_errS_of_cutoff h
  have hneg : ∀ x : R3, (x 0 = -L / 2 ∨ x 1 = -L / 2 ∨ x 2 = -L / 2 ∨ x 2 = L / 2) → ψ x = 0 := by
    intro x hx
    by_contra hne
    obtain ⟨h0, h1, h2, h3⟩ := hψ x hne
    rcases hx with h | h | h | h <;> linarith
  constructor
  · apply key
    fin_cases j
    · exact Or.inr (Or.inl (by simp [boxPoint_coord]))
    · exact Or.inl (by simp [boxPoint_coord])
    · exact Or.inr (Or.inr (hneg _ (Or.inr (Or.inr (Or.inr (by simp [boxPoint_coord]))))))
  · apply key
    refine Or.inr (Or.inr (hneg _ ?_))
    fin_cases j
    · exact Or.inl (by simp [boxPoint_coord])
    · exact Or.inr (Or.inl (by simp [boxPoint_coord]))
    · exact Or.inr (Or.inr (Or.inl (by simp [boxPoint_coord])))

theorem abs_errS_le (hs : 0 < s) {x : R3} (hx : x 1 ≤ b) {Mψ ε₀ : ℝ} (hMψ : ∀ y, |ψ y| ≤ Mψ)
    (hε : ∀ p, |faceErr s c g p| ≤ ε₀) : |errS c b s g ψ x| ≤ Mψ * ε₀ := by
  have h1 : cutS b s x = 1 := cutS_eq_one hs (by linarith)
  unfold errS
  rw [h1, mul_one, abs_mul]
  exact mul_le_mul (hMψ x) (hε _) (abs_nonneg _) ((abs_nonneg _).trans (hMψ x))

theorem abs_gradVec_errS_le (hs : 0 < s) (hgc : HasCompactSupport g)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {x : R3} (hx : x 1 ≤ b) (i : Fin 3)
    {Mψ Mψ₁ ε₀ ε₁ : ℝ} (hMψ : ∀ y, |ψ y| ≤ Mψ) (hMψ₁ : ∀ y, ‖fderiv ℝ ψ y‖ ≤ Mψ₁)
    (hε : ∀ p, |faceErr s c g p| ≤ ε₀)
    (hε₁ : ∀ p, |fderiv ℝ (faceErr s c g) p (facePrL (EuclideanSpace.single i 1))| ≤ ε₁) :
    |gradVec (errS c b s g ψ) x i| ≤ Mψ * ε₁ + Mψ₁ * ε₀ := by
  have hev : errS c b s g ψ =ᶠ[𝓝 x] fun y => ψ y * faceErr s c g (facePrL y) := by
    filter_upwards [cutS_eventuallyEq_one hs (show x 1 < b + s / 4 by linarith)] with y hy
    simp [errS, hy]
  have hdF : Differentiable ℝ (faceErr s c g) :=
    (contDiff_faceErr hs hgc hg).differentiable (by simp)
  have hdψ : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hF := ((hdF (facePrL x)).hasFDerivAt).comp x facePrL.hasFDerivAt
  have h : HasFDerivAt (fun y => ψ y * faceErr s c g (facePrL y)) _ x :=
    (hdψ x).hasFDerivAt.mul hF
  unfold gradVec
  rw [hev.fderiv_eq, h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  have hn : ‖(EuclideanSpace.single i (1 : ℝ) : R3)‖ = 1 := by simp
  have hb1 : |fderiv ℝ ψ x (EuclideanSpace.single i 1)| ≤ Mψ₁ := by
    have := (fderiv ℝ ψ x).le_opNorm (EuclideanSpace.single i 1)
    rw [hn, mul_one, Real.norm_eq_abs] at this
    exact this.trans (hMψ₁ x)
  calc |ψ x * fderiv ℝ (faceErr s c g) (facePrL x) (facePrL (EuclideanSpace.single i 1)) +
        faceErr s c g (facePrL x) * fderiv ℝ ψ x (EuclideanSpace.single i 1)|
      ≤ |ψ x| * |fderiv ℝ (faceErr s c g) (facePrL x) (facePrL (EuclideanSpace.single i 1))| +
        |faceErr s c g (facePrL x)| * |fderiv ℝ ψ x (EuclideanSpace.single i 1)| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ Mψ * ε₁ + ε₀ * Mψ₁ :=
        add_le_add (mul_le_mul (hMψ x) (hε₁ _) (abs_nonneg _) ((abs_nonneg _).trans (hMψ x)))
          (mul_le_mul (hε _) hb1 (abs_nonneg _) ((abs_nonneg _).trans (hε (facePrL x))))
    _ = Mψ * ε₁ + Mψ₁ * ε₀ := by ring

theorem coord_one_le_of_mem_box {L : ℝ} {x : R3} (hx : x ∈ boxSetND b3 L) : x 1 ≤ L / 2 := by
  have := (hx 1).2
  simpa [b3, EuclideanSpace.inner_single_left] using this

/-- **Step 2 of P3 (data replacement)**: the DtN pairing of the edge datum `ψ · (g − g∘ρ)`
(Dirichlet face `{x₁ = L/2}`, vanishing on the Neumann face `{x₀ = L/2}`) is the limit, as the
poles approach the face, of the pairing of the explicit lift `ψ θ_s U_s / 2π`, with an explicit
error `η s → 0`. -/
theorem exists_abs_pairing_edgeDatum_sub_liftS_le {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (hgc : HasCompactSupport g)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hψc : HasCompactSupport ψ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψbd : ∀ x : R3, ψ x ≠ 0 → -L / 2 < x 0 ∧ -L / 2 < x 1 ∧ -L / 2 < x 2 ∧ x 2 < L / 2)
    (H : H1Box3 L) :
    ∃ η : ℝ → ℝ, Tendsto η (𝓝[>] 0) (𝓝 0) ∧ ∀ s (hs : 0 < s),
      |weakAnisoDtNPairing hL hc_min hA hE
          (embH1 L hL (edgeDatum (L / 2) g ψ) ((contDiff_edgeDatum hg hψ).of_le (by simp))) H -
        weakAnisoDtNPairing hL hc_min hA hE
          (embH1 L hL (liftS (L / 2) (L / 2) s g ψ)
            ((contDiff_liftS hs hgc hg hψ).of_le (by simp))) H| ≤ η s := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  obtain ⟨Mψ, hMψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  obtain ⟨Mψ₁, hMψ₁⟩ := (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hψc.fderiv ℝ)
  have hMψ' : ∀ y, |ψ y| ≤ Mψ := fun y => by simpa [Real.norm_eq_abs] using hMψ y
  obtain ⟨ε₀, hε₀, hb₀⟩ := exists_faceErr_bound hgc hg1 (L / 2)
  choose ε hε hb using fun i : Fin 3 =>
    exists_fderiv_faceErr_bound hgc hg (L / 2) (facePrL (EuclideanSpace.single i 1))
  set ε₁ : ℝ → ℝ := fun s => ε 0 s + ε 1 s + ε 2 s
  have hε₁ : Tendsto ε₁ (𝓝[>] 0) (𝓝 0) := by simpa using ((hε 0).add (hε 1)).add (hε 2)
  have hb₁ : ∀ s, 0 < s → ∀ i p, |fderiv ℝ (faceErr s (L / 2) g) p
      (facePrL (EuclideanSpace.single i 1))| ≤ ε₁ s := by
    intro s hs i p
    have h0 := (abs_nonneg _).trans (hb 0 s hs p)
    have h1 := (abs_nonneg _).trans (hb 1 s hs p)
    have h2 := (abs_nonneg _).trans (hb 2 s hs p)
    have hle : ε i s ≤ ε 0 s + ε 1 s + ε 2 s := by
      fin_cases i <;> simp <;> linarith
    exact (hb i s hs p).trans hle
  set V := (μBox3 L).real Set.univ
  set K := C_max * (C_max / c_min)
  set M0 : ℝ → ℝ := fun s => Mψ * ε₀ s
  set M1 : ℝ → ℝ := fun s => Mψ * ε₁ s + Mψ₁ * ε₀ s
  refine ⟨fun s => K * √(V * (M0 s ^ 2 + 3 * M1 s ^ 2)) * ‖H‖, ?_, fun s hs => ?_⟩
  · have h0 : Tendsto M0 (𝓝[>] 0) (𝓝 0) := by simpa using hε₀.const_mul Mψ
    have h1 : Tendsto M1 (𝓝[>] 0) (𝓝 0) := by
      simpa using (hε₁.const_mul Mψ).add (hε₀.const_mul Mψ₁)
    have h2 : Tendsto (fun s => V * (M0 s ^ 2 + 3 * M1 s ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((h0.pow 2).add ((h1.pow 2).const_mul 3)).const_mul V
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
    simpa using (h3.const_mul K).mul_const ‖H‖
  · have htr := hasSameBdryTrace_liftS_sub_errS (L := L) hs hgc hg.continuous hψbd
    have hmain := abs_weakAnisoDtNPairing_sub_le_of_trace hL hc_min hA hE
      ((contDiff_liftS hs hgc hg hψ).of_le (by simp)) ((contDiff_errS hs hgc hg hψ).of_le (by simp))
      ((contDiff_edgeDatum hg hψ).of_le (by simp)) htr H
    refine hmain.trans ?_
    have hK : 0 ≤ K := mul_nonneg (cmax_nonneg hc_min hE) (div_nonneg (cmax_nonneg hc_min hE)
      hc_min.le)
    show _ ≤ K * √(V * (M0 s ^ 2 + 3 * M1 s ^ 2)) * ‖H‖
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK) (norm_nonneg _)
    have hsq := norm_embH1_sq_le hL ((contDiff_errS (c := L / 2) (b := L / 2) hs hgc hg hψ).of_le
      (by simp)) (M₀ := M0 s) (M₁ := M1 s)
      (fun x hx => abs_errS_le hs (coord_one_le_of_mem_box hx) hMψ' (hb₀ s hs))
      (fun x hx i => abs_gradVec_errS_le hs hgc hg hψ (coord_one_le_of_mem_box hx) i hMψ' hMψ₁
        (hb₀ s hs) (hb₁ s hs i))
    have := Real.abs_le_sqrt hsq
    rwa [abs_of_nonneg (norm_nonneg _)] at this

end Lift

section Green

open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D

/-- The coordinate Laplacian `Σⱼ ∂ⱼ∂ⱼ v`. -/
def lapR (v : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) : ℝ :=
  ∑ j : Fin 3, gradVec (fun z => gradVec v z j) x j

theorem divAnisoOpR_isoMat3_one (v : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    divAnisoOpR (isoMat3 fun _ => 1) v x = lapR v x := by
  unfold divAnisoOpR lapR
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [isoMat3_apply, gradVec]
  · intro j _ hji
    simp [isoMat3_apply, Ne.symm hji]
  · simp

/-- **Face Green identity for the Laplace DtN pairing.** For `C²` data `v` and a `C²` test `h`
whose trace lives on the face `{x₀ = L/2}` only,
`⟨Λ₁ v, h⟩ = ∫_{x₀ = L/2} h ∂₀v − ∫_Q h Δv − ∫_Q w Δh`, where `w = u_v − v ∈ H¹₀` is the
correction of the weak lift. -/
theorem pairing_one_eq_face_sub_interior {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hA : ∀ i j : Fin 3, Continuous (fun x => isoMat3 (fun _ => 1) x i j))
    (hE : IsAnisoElliptic c_min C_max (isoMat3 fun _ => 1))
    {v h : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ}
    (hv : ContDiff ℝ 2 v) (hh : ContDiff ℝ 2 h)
    (hhb : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      (j ≠ 0 → h (boxPoint b3 j (L / 2) y) = 0) ∧ h (boxPoint b3 j (-L / 2) y) = 0) :
    weakAnisoDtNPairing hL hc_min hA hE (embH1 L hL v (hv.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num))) =
      (∫ y in boxCube 2 L, h (boxPoint b3 0 (L / 2) y) * gradVec v (boxPoint b3 0 (L / 2) y) 0) -
        (∫ x in boxSetND b3 L, h x * lapR v x) -
        ∫ x, lapR h x * (((weakAnisoDirichletLift hL hc_min hA hE
            (embH1 L hL v (hv.of_le (by norm_num))) - embH1 L hL v (hv.of_le (by norm_num))).1 x :
              EuclideanSpace ℝ (Fin 4)) 0) ∂(μBox3 L) := by
  set V := embH1 L hL v (hv.of_le (by norm_num))
  set Hh := embH1 L hL h (hh.of_le (by norm_num))
  set w := weakAnisoDirichletLift hL hc_min hA hE V - V
  have hw : w ∈ H10Box3 L hL := weakAnisoDirichletLift_sub_mem hL hc_min hA hE V
  have hsymm : ∀ x, (isoMat3 (fun _ => (1 : ℝ)) x).IsSymm := fun x => (hE x).1
  -- split the lift
  have e0 : weakAnisoDtNPairing hL hc_min hA hE V Hh =
      h1AnisoBilin L (isoMat3 fun _ => 1) V Hh + h1AnisoBilin L (isoMat3 fun _ => 1) w Hh := by
    unfold weakAnisoDtNPairing
    rw [← h1AnisoBilin_add_left hc_min hA hE]
    congr 1
    simp [w]
  -- the correction term
  have hAc2 : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => isoMat3 (fun _ => (1 : ℝ)) x i j) :=
    fun i j => contDiff_isoMat3 contDiff_const i j
  have e1 : h1AnisoBilin L (isoMat3 fun _ => 1) w Hh =
      -∫ x, lapR h x * ((w.1 x : EuclideanSpace ℝ (Fin 4)) 0) ∂(μBox3 L) := by
    rw [h1AnisoBilin_symm hsymm, h1AnisoBilin_embH1_eq_neg_div hL hc_min hAc2 hE hh hw]
    simp_rw [divAnisoOpR_isoMat3_one]
  -- the smooth term by Green's first identity
  have e2 : h1AnisoBilin L (isoMat3 fun _ => 1) V Hh =
      (∫ y in boxCube 2 L, h (boxPoint b3 0 (L / 2) y) * gradVec v (boxPoint b3 0 (L / 2) y) 0) -
        ∫ x in boxSetND b3 L, h x * lapR v x := by
    rw [h1AnisoBilin_embH1]
    have hgr := box_greens_first_identity_R3 hL hh hv
    have hdot : ∀ x, dotProduct (gradVec v x) ((isoMat3 (fun _ => (1 : ℝ)) x).mulVec (gradVec h x)) =
        ∑ j : Fin 3, gradVec h x j * gradVec v x j := by
      intro x
      simp only [isoMat3, Matrix.one_mulVec, one_smul, dotProduct]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hgv : ∀ j, ContDiff ℝ 1 (fun z => gradVec v z j) := fun j =>
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
        (contDiff_succ_iff_fderiv.mp hv).2.2
    have hc1 : Continuous fun x => h x * lapR v x := by
      unfold lapR
      exact hh.continuous.mul (continuous_finsetSum _ fun j _ =>
        continuous_gradVec_coord_h1 (hgv j) j)
    have hc2 : Continuous fun x => ∑ j : Fin 3, gradVec h x j * gradVec v x j :=
      continuous_finsetSum _ fun j _ => (continuous_gradVec_coord_h1 (hh.of_le (by norm_num)) j).mul
        (continuous_gradVec_coord_h1 (hv.of_le (by norm_num)) j)
    have hi : ∀ {f : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ},
        Continuous f → IntegrableOn f (boxSetND b3 L) := fun hf =>
      (hf.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hsum : (∑ j : Fin 3, ∫ y in boxCube 2 L,
        (h (boxPoint b3 j (L / 2) y) * gradVec v (boxPoint b3 j (L / 2) y) j -
         h (boxPoint b3 j (-L / 2) y) * gradVec v (boxPoint b3 j (-L / 2) y) j)) =
        ∫ y in boxCube 2 L, h (boxPoint b3 0 (L / 2) y) * gradVec v (boxPoint b3 0 (L / 2) y) 0 := by
      rw [Fin.sum_univ_three]
      have hz : ∀ j : Fin 3, ∫ y in boxCube 2 L,
          (h (boxPoint b3 j (L / 2) y) * gradVec v (boxPoint b3 j (L / 2) y) j -
           h (boxPoint b3 j (-L / 2) y) * gradVec v (boxPoint b3 j (-L / 2) y) j) =
          ∫ y in boxCube 2 L, (if j = 0 then h (boxPoint b3 j (L / 2) y) *
            gradVec v (boxPoint b3 j (L / 2) y) j else 0) := by
        intro j
        refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y hy => ?_
        obtain ⟨hp, hn⟩ := hhb j y hy
        split_ifs with hj
        · rw [hn]; ring
        · rw [hp hj, hn]; ring
      rw [hz 0, hz 1, hz 2]
      simp
    unfold anisoWeakBilin anisoWeakEnergy
    simp_rw [hdot]
    have hgr' : ∫ x in boxSetND b3 L, (h x * lapR v x +
        ∑ j : Fin 3, gradVec h x j * gradVec v x j) = _ := hgr
    rw [← hsum, ← hgr', integral_add (hi hc1) (hi hc2)]
    ring
  rw [e0, e1, e2]; ring

end Green

section Limit

open MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D
open MathlibExt.Analysis.Scattering.EdgeDipoleImages3D

variable {c b s : ℝ} {g : ℝ × ℝ → ℝ} {ψ : R3 → ℝ}

/-- The normal-derivative kernel of the edge Poisson integral on the Neumann face. -/
def kerN (c b s : ℝ) (x : R3) (w : ℝ × ℝ) : ℝ :=
  6 * (b + s - x 1) * (w.1 - c) / ‖x - facePt (b + s) w‖ ^ 5

/-- On the Neumann face the normal derivative of the lift sees only the Poisson integral. -/
theorem gradVec_liftS_zero_of_neumann (hs : 0 < s) (hgc : HasCompactSupport g)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {x : R3} (hx0 : x 0 = c)
    (hx1 : x 1 ≤ b) :
    gradVec (liftS c b s g ψ) x 0 = ψ x * (∫ w, g w * kerN c b s x w) / (2 * Real.pi) := by
  have hxU : x ∈ belowPoles b s := show x 1 < b + s by linarith
  have hU := ((contDiffOn_edgePoisson (c := c) hg hgc).differentiableOn (by simp)).differentiableAt
    ((isOpen_belowPoles b s).mem_nhds hxU)
  have hχ : Differentiable ℝ (fun y => ψ y * cutS b s y) :=
    (hψ.mul (contDiff_cutS b s)).differentiable (by simp)
  have h : HasFDerivAt (fun y => (2 * Real.pi)⁻¹ * (ψ y * cutS b s y * edgePoisson c b s g y))
      ((2 * Real.pi)⁻¹ • ((ψ x * cutS b s x) • fderiv ℝ (edgePoisson c b s g) x +
        edgePoisson c b s g x • fderiv ℝ (fun y => ψ y * cutS b s y) x)) x :=
    ((hχ x).hasFDerivAt.mul hU.hasFDerivAt).const_mul _
  have hU0 : edgePoisson c b s g x = 0 := edgePoisson_of_eq hx0
  have hc1 : cutS b s x = 1 := cutS_eq_one hs (by linarith)
  unfold gradVec
  rw [show liftS c b s g ψ = fun y => (2 * Real.pi)⁻¹ * (ψ y * cutS b s y * edgePoisson c b s g y)
    from funext fun y => by unfold liftS; ring, h.fderiv]
  have hn := fderiv_edgePoisson_normal hg hgc hxU hx0
  simp only [add_apply, smul_apply, smul_eq_mul, hU0, zero_mul, add_zero, hc1, mul_one, hn]
  unfold kerN
  ring

/-- Joint continuity of the kernel integrand when the data stay off the edge line. -/
theorem continuous_kerN_integrand (hg : Continuous g) (hgs : ∀ w ∈ tsupport g, w.1 < c)
    {X : Type*} [TopologicalSpace X] {xf : X → R3} (hxf : Continuous xf)
    (hxc : ∀ q, xf q 0 = c) {sf : X → ℝ} (hsf : Continuous sf) :
    Continuous (fun p : X × (ℝ × ℝ) => g p.2 * kerN c b (sf p.1) (xf p.1) p.2) := by
  refine continuous_of_tsupport fun p hp => ?_
  have hp2 : p.2 ∈ tsupport g := by
    have h1 := tsupport_mul_subset_left hp
    exact tsupport_comp_subset_preimage g (f := Prod.snd) continuous_snd h1
  have hne : xf p.1 - facePt (b + sf p.1) p.2 ≠ 0 := by
    intro h0
    have := congrArg (fun z : R3 => z 0) h0
    simp [hxc p.1] at this
    linarith [hgs p.2 hp2]
  have hn : ‖xf p.1 - facePt (b + sf p.1) p.2‖ ^ 5 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hne)
  have hcf : Continuous fun p : X × (ℝ × ℝ) => xf p.1 - facePt (b + sf p.1) p.2 := by
    have : Continuous fun p : X × (ℝ × ℝ) => facePt (b + sf p.1) p.2 := by
      unfold facePt; fun_prop
    exact (hxf.comp continuous_fst).sub this
  refine ((hg.comp continuous_snd).continuousAt).mul ?_
  unfold kerN
  refine ContinuousAt.div ?_ ((hcf.norm.pow 5).continuousAt) hn
  have : Continuous fun p : X × (ℝ × ℝ) => xf p.1 1 := by
    exact (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).continuous.comp
      (hxf.comp (continuous_fst : Continuous (Prod.fst : X × (ℝ × ℝ) → X)))
  have hw : Continuous fun p : X × (ℝ × ℝ) => p.2.1 - c := by fun_prop
  exact (((continuous_const.mul ((continuous_const.add (hsf.comp continuous_fst)).sub this)).mul
    hw)).continuousAt

/-- **Step 4 of P3 (the edge kernel)**: as the poles approach the Dirichlet face, the face term of
the Green identity for the explicit lift tends to the double integral against the kernel
`6 (L/2 − x₁)(w₀ − L/2)/|x − (w₀, L/2, w₂)|⁵` (`= −2π K_W`), provided the data stay off the edge
line. -/
theorem tendsto_faceTerm_liftS {L : ℝ} (hgc : HasCompactSupport g) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hgs : ∀ w ∈ tsupport g, w.1 < L / 2) {h : R3 → ℝ}
    (hh : Continuous h) :
    Tendsto (fun s => ∫ y in boxCube 2 L, h (boxPoint b3 0 (L / 2) y) *
        gradVec (liftS (L / 2) (L / 2) s g ψ) (boxPoint b3 0 (L / 2) y) 0) (𝓝[>] 0)
      (𝓝 (∫ y in boxCube 2 L, h (boxPoint b3 0 (L / 2) y) * (ψ (boxPoint b3 0 (L / 2) y) *
        (∫ w, g w * kerN (L / 2) (L / 2) 0 (boxPoint b3 0 (L / 2) y) w) / (2 * Real.pi)))) := by
  set bp : (Fin 2 → ℝ) → R3 := fun y => boxPoint b3 0 (L / 2) y
  have hbp : Continuous bp := continuous_boxPoint b3 0 (L / 2)
  have hbp0 : ∀ y, bp y 0 = L / 2 := fun y => by simp [bp, boxPoint_coord]
  have hbp1 : ∀ y, bp y 1 = y 0 := fun y => by simp [bp, boxPoint_coord]
  set K := tsupport g
  have hK : IsCompact K := hgc
  -- inner integral, as a function of (s, y)
  set G : ℝ × (Fin 2 → ℝ) → ℝ := fun q => ∫ w in K, g w * kerN (L / 2) (L / 2) q.1 (bp q.2) w
  have hG : Continuous G := by
    have hf := continuous_kerN_integrand (c := L / 2) (b := L / 2) hg.continuous hgs
      (X := ℝ × (Fin 2 → ℝ)) (xf := fun q : ℝ × (Fin 2 → ℝ) => bp q.2) (hbp.comp continuous_snd)
      (fun q => hbp0 q.2) (sf := fun q : ℝ × (Fin 2 → ℝ) => q.1) continuous_fst
    exact continuous_parametric_integral_of_continuous (f := fun (q : ℝ × (Fin 2 → ℝ)) (w : ℝ × ℝ) =>
      g w * kerN (L / 2) (L / 2) q.1 (bp q.2) w) hf hK
  have hGall : ∀ q, G q = ∫ w, g w * kerN (L / 2) (L / 2) q.1 (bp q.2) w := fun q =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
      rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
  set Φ : ℝ → (Fin 2 → ℝ) → ℝ := fun s y => h (bp y) * (ψ (bp y) * G (s, y) / (2 * Real.pi))
  have hΦ : Continuous (Function.uncurry Φ) := by
    have : Continuous fun p : ℝ × (Fin 2 → ℝ) => G (p.1, p.2) := hG
    exact ((hh.comp (hbp.comp continuous_snd)).mul
      (((hψ.continuous.comp (hbp.comp continuous_snd)).mul this).div_const _))
  set I : Set (Fin 2 → ℝ) := Set.Icc (fun _ => -L / 2) (fun _ => L / 2)
  have hI : IsCompact I := isCompact_Icc
  have hcont : Continuous fun s => ∫ y in I, Φ s y :=
    continuous_parametric_integral_of_continuous hΦ hI
  have hIoc : ∀ s, ∫ y in boxCube 2 L, Φ s y = ∫ y in I, Φ s y := fun s =>
    setIntegral_congr_set (by
      show (Set.univ.pi fun _ : Fin 2 => Set.Ioc (-L / 2) (L / 2)) =ᵐ[volume] I
      rw [volume_pi]; exact Measure.univ_pi_Ioc_ae_eq_Icc)
  have hlim : Tendsto (fun s => ∫ y in boxCube 2 L, Φ s y) (𝓝[>] 0)
      (𝓝 (∫ y in boxCube 2 L, Φ 0 y)) := by
    simp_rw [hIoc]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hval : (∫ y in boxCube 2 L, Φ 0 y) = ∫ y in boxCube 2 L, h (bp y) * (ψ (bp y) *
      (∫ w, g w * kerN (L / 2) (L / 2) 0 (bp y) w) / (2 * Real.pi)) := by
    simp only [Φ, hGall]
  rw [hval] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => ?_)
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y hy => ?_
  have hy1 : bp y 1 ≤ L / 2 := by rw [hbp1]; exact (hy 0 (Set.mem_univ _)).2
  simp only [Φ]
  rw [gradVec_liftS_zero_of_neumann hs hgc hg hψ (hbp0 y) hy1, hGall]

end Limit

/-! ## Step 3b: the interior terms -/

section Interior

open Laplacian
open scoped ContDiff
open MathlibExt.Analysis.PDE.WeylLemmaBall
open MathlibExt.Analysis.PDE.CoordReflectWeyl
open MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D
open MathlibExt.Analysis.Scattering.EdgeDipoleImages3D

theorem lapR_eq_laplacian {v : R3 → ℝ} (hv : ContDiff ℝ 2 v) (x : R3) : lapR v x = Δ v x := by
  rw [laplacian_eq_sum_secondDeriv hv]
  unfold lapR
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [secondDeriv, gradVec, EuclideanSpace.basisFun_apply]

/-- Joint continuity of the partial Laplacian. -/
theorem continuousAt_laplacian_param {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P × R3 → ℝ} {q : P × R3} (hG : ContDiffAt ℝ ∞ G q) :
    ContinuousAt (fun q : P × R3 => Δ (fun y => G (q.1, y)) q.2) q := by
  set H1 : P × R3 → (R3 →L[ℝ] ℝ) := fun q => fderiv ℝ (fun y => G (q.1, y)) q.2
  have h1 : ContDiffAt ℝ ∞ H1 q := by
    refine ContDiffAt.fderiv (n := ∞) (f := fun (q : P × R3) y => G (q.1, y)) (g := fun q => q.2)
      ?_ (contDiffAt_snd (n := ∞))
      (by simp)
    exact hG.comp _ (by fun_prop)
  set H2 : P × R3 → (R3 →L[ℝ] R3 →L[ℝ] ℝ) := fun q => fderiv ℝ (fun y => H1 (q.1, y)) q.2
  have h2 : ContDiffAt ℝ ∞ H2 q := by
    refine ContDiffAt.fderiv (n := ∞) (f := fun (q : P × R3) y => H1 (q.1, y)) (g := fun q => q.2)
      ?_ (contDiffAt_snd (n := ∞))
      (by simp)
    exact h1.comp _ (by fun_prop)
  have he : (fun q : P × R3 => Δ (fun y => G (q.1, y)) q.2) = fun q =>
      ∑ i, H2 q (stdOrthonormalBasis ℝ R3 i) (stdOrthonormalBasis ℝ R3 i) := by
    funext q
    rw [EdgeDipoleImages3D.laplacian_eq_sum_fderiv_fderiv]
  rw [he]
  refine tendsto_finsetSum _ fun i _ => ?_
  exact ((h2.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const)

open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D in
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D in
/-- **The interior term of the Green identity, by the a-priori estimate and Poincaré.** -/
theorem abs_interior_le {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hA : ∀ i j : Fin 3, Continuous (fun x => isoMat3 (fun _ => 1) x i j))
    (hE : IsAnisoElliptic c_min C_max (isoMat3 fun _ => 1))
    {v f : R3 → ℝ} (hv : ContDiff ℝ 2 v) (hf : Continuous f) :
    |∫ x, f x * (((weakAnisoDirichletLift hL hc_min hA hE
            (embH1 L hL v (hv.of_le (by norm_num))) - embH1 L hL v (hv.of_le (by norm_num))).1 x :
              EuclideanSpace ℝ (Fin 4)) 0) ∂(μBox3 L)| ≤
      L ^ 2 / (12 * c_min) * √(∫ x in boxSetND b3 L, f x ^ 2) *
        √(∫ x in boxSetND b3 L, lapR v x ^ 2) := by
  have hA2 : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => isoMat3 (fun _ => (1 : ℝ)) x i j) :=
    fun i j => contDiff_isoMat3 contDiff_const i j
  set V := embH1 L hL v (hv.of_le (by norm_num))
  set w := weakAnisoDirichletLift hL hc_min hA hE V - V with hwdef
  have hw : w ∈ H10Box3 L hL := weakAnisoDirichletLift_sub_mem hL hc_min hA hE V
  let fLp : Lp ℝ 2 (μBox3 L) := (memLp_two_μBox3_of_continuous L hf).toLp f
  have heq : ∫ x, f x * ((w.1 x : EuclideanSpace ℝ (Fin 4)) 0) ∂(μBox3 L) = ⟪fLp, h1ValLp L w⟫ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L hf).coeFn_toLp,
      valProjCLM.coeFn_compLp w.1] with x h1 h2
    change f x * (w.1 x 0) = inner ℝ (fLp x) ((valProjCLM.compLp w.1) x)
    rw [h1, h2]; simp [valProjCLM, mul_comm]
  have hfn : ‖fLp‖ = √(∫ x in boxSetND b3 L, f x ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg fLp)]
    congr 1
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L hf).coeFn_toLp] with x hx
    change inner ℝ (fLp x) (fLp x) = _
    rw [hx]; simp [sq]
  have hap : h1GradNormSq L w ≤ (L ^ 2 / (12 * c_min ^ 2)) *
      ∫ x in boxSetND b3 L, (divAnisoOpR (isoMat3 fun _ => 1) v x) ^ 2 :=
    aniso_box_H1_apriori_est_weak hL hc_min hA2 hE hv
  simp_rw [divAnisoOpR_isoMat3_one] at hap
  have hp := h10_poincare_ineq hL hw
  set I := ∫ x in boxSetND b3 L, lapR v x ^ 2
  have hI : 0 ≤ I := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ => sq_nonneg _
  have ha : 0 ≤ L ^ 2 / (12 * c_min) := by positivity
  have hwn : ‖h1ValLp L w‖ ≤ L ^ 2 / (12 * c_min) * √I := by
    rw [← Real.sqrt_sq (norm_nonneg (h1ValLp L w)), ← Real.sqrt_sq ha,
      ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : ‖h1ValLp L w‖ ^ 2 = h1ValNormSq L w := rfl
    rw [h1]
    calc h1ValNormSq L w ≤ (L ^ 2 / 12) * h1GradNormSq L w := hp
      _ ≤ (L ^ 2 / 12) * ((L ^ 2 / (12 * c_min ^ 2)) * I) := by gcongr
      _ = (L ^ 2 / (12 * c_min)) ^ 2 * I := by field_simp
  rw [heq]
  calc |⟪fLp, h1ValLp L w⟫| ≤ ‖fLp‖ * ‖h1ValLp L w‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖fLp‖ * (L ^ 2 / (12 * c_min) * √I) := by gcongr
    _ = _ := by rw [hfn]; ring

/-- **The lift is harmonic where the cut-off is `≡ 1`.** -/
theorem lapR_liftS_eq_zero {c b s : ℝ} {g : ℝ × ℝ → ℝ} {ψ : R3 → ℝ} (hs : 0 < s)
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {x : R3} (hx : x 1 ≤ b) (hψx : ψ =ᶠ[𝓝 x] fun _ => 1) :
    lapR (liftS c b s g ψ) x = 0 := by
  rw [lapR_eq_laplacian ((contDiff_liftS hs hgc hg hψ).of_le (by simp))]
  have hxb : x ∈ belowPoles b s := show x 1 < b + s by linarith
  have hev : liftS c b s g ψ =ᶠ[𝓝 x] ((2 * Real.pi)⁻¹ • edgePoisson c b s g) := by
    filter_upwards [hψx, cutS_eventuallyEq_one hs (show x 1 < b + s / 4 by linarith)]
      with y h1 h2
    simp only [liftS, Pi.smul_apply, smul_eq_mul]
    rw [h1, h2]; ring
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
    InnerProductSpace.laplacian_smul _ (((contDiffOn_edgePoisson hg hgc).contDiffAt
    ((isOpen_belowPoles b s).mem_nhds hxb)).of_le (by simp)),
    laplacian_edgePoisson_eq_zero hg hgc hxb, smul_zero]

/-- **The first interior term vanishes** when the cut-off is `≡ 1` near the support of the test. -/
theorem integral_mul_lapR_liftS_eq_zero {L s : ℝ} {g : ℝ × ℝ → ℝ} {ψ h : R3 → ℝ} (hs : 0 < s)
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψh : ∀ x ∈ boxSetND b3 L, h x ≠ 0 → ψ =ᶠ[𝓝 x] fun _ => 1) :
    ∫ x in boxSetND b3 L, h x * lapR (liftS (L / 2) (L / 2) s g ψ) x = 0 := by
  refine (setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => ?_).trans
    (integral_zero _ _)
  by_cases hh : h x = 0
  · simp [hh]
  · rw [lapR_liftS_eq_zero hs hgc hg hψ (coord_one_le_of_mem_box hx) (hψh x hx hh), mul_zero]

theorem coord_zero_le_of_mem_box {L : ℝ} {x : R3} (hx : x ∈ boxSetND b3 L) : x 0 ≤ L / 2 := by
  have := (hx 0).2
  simpa [b3, EuclideanSpace.inner_single_left] using this

theorem coord_le_of_mem_closure_box {L : ℝ} {x : R3} (hx : x ∈ closure (boxSetND b3 L)) :
    x 0 ≤ L / 2 ∧ x 1 ≤ L / 2 := by
  have h : closure (boxSetND b3 L) ⊆ {y : R3 | y 0 ≤ L / 2 ∧ y 1 ≤ L / 2} :=
    closure_minimal (fun y hy => ⟨coord_zero_le_of_mem_box hy, coord_one_le_of_mem_box hy⟩)
      ((isClosed_le (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).continuous
        continuous_const).inter
        (isClosed_le (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).continuous continuous_const))
  exact h hx

/-- The cut-off image kernel as a function of `((s, w), x)`. -/
noncomputable def kerG (c b : ℝ) (ψ : R3 → ℝ) (q : (ℝ × (ℝ × ℝ)) × R3) : ℝ :=
  ψ q.2 * edgeDipole 0 c 1 (facePt (b + q.1.1) q.1.2) q.2

theorem contDiff_facePt_joint (b : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × (ℝ × ℝ) => facePt (b + p.1) p.2) := by
  unfold facePt; fun_prop

theorem contDiffAt_kerG {c b : ℝ} {ψ : R3 → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {q : (ℝ × (ℝ × ℝ)) × R3} (h1 : q.2 ≠ facePt (b + q.1.1) q.1.2)
    (h2 : q.2 ≠ coordReflect 0 c (facePt (b + q.1.1) q.1.2)) :
    ContDiffAt ℝ ∞ (kerG c b ψ) q := by
  have hz : ContDiff ℝ ∞ (fun q : (ℝ × (ℝ × ℝ)) × R3 => facePt (b + q.1.1) q.1.2) :=
    (contDiff_facePt_joint b).comp contDiff_fst
  have hzr : ContDiff ℝ ∞ (fun q : (ℝ × (ℝ × ℝ)) × R3 =>
      coordReflect 0 c (facePt (b + q.1.1) q.1.2)) := (contDiff_coordReflect 0 c).comp hz
  have d1 : ContDiffAt ℝ ∞ ((fun p : R3 × R3 => dipole 1 p.2 p.1) ∘
      fun q : (ℝ × (ℝ × ℝ)) × R3 => (q.2, facePt (b + q.1.1) q.1.2)) q :=
    ContDiffAt.comp q (contDiffAt_dipole_joint 1 h1) (contDiff_snd.prodMk hz).contDiffAt
  have d2 : ContDiffAt ℝ ∞ ((fun p : R3 × R3 => dipole 1 p.2 p.1) ∘
      fun q : (ℝ × (ℝ × ℝ)) × R3 => (q.2, coordReflect 0 c (facePt (b + q.1.1) q.1.2))) q :=
    ContDiffAt.comp q (contDiffAt_dipole_joint 1 h2) (contDiff_snd.prodMk hzr).contDiffAt
  exact (hψ.comp contDiff_snd).contDiffAt.mul (d1.sub d2)

/-- **Step 3b, the kernel bound.** Fix a compact face patch `k` off the Neumann face and a cut-off
`ψ ≡ 1` within `δ` of it. Then on the cube `|Δ(lift_s)| ≤ M ∫|g|` for every datum `g`
supported in `k` and every pole height `s ∈ (0, 1]`. -/
theorem exists_abs_lapR_liftS_le {L δ : ℝ} {k : Set (ℝ × ℝ)} (hk : IsCompact k)
    (hkc : ∀ w ∈ k, w.1 < L / 2) (hδ : 0 < δ) {ψ : R3 → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ1 : ∀ y, ∀ w ∈ k, ‖y - facePt (L / 2) w‖ < δ → ψ y = 1) :
    ∃ M, 0 ≤ M ∧ ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ k → ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ boxSetND b3 L,
        |lapR (liftS (L / 2) (L / 2) s g ψ) x| ≤ M * ∫ w, |g w| := by
  set K : Set R3 := closure (boxSetND b3 L) ∩ {x | ∀ w ∈ k, δ ≤ ‖x - facePt (L / 2) w‖}
  have hKc : IsCompact K := by
    refine (isCompact_closedBox3 L).of_isClosed_subset ?_ ?_
    · refine isClosed_closure.inter ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun w => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop)
    · exact Set.inter_subset_left.trans (closure_minimal (boxSetND_subset_closedBox3 L)
        (isCompact_closedBox3 L).isClosed)
  set C : Set ((ℝ × (ℝ × ℝ)) × R3) := (Set.Icc (0 : ℝ) 1 ×ˢ k) ×ˢ K
  have hCc : IsCompact C := ((isCompact_Icc).prod hk).prod hKc
  have hne : ∀ q ∈ C, q.2 ≠ facePt (L / 2 + q.1.1) q.1.2 ∧
      q.2 ≠ coordReflect 0 (L / 2) (facePt (L / 2 + q.1.1) q.1.2) := by
    rintro ⟨⟨s, w⟩, x⟩ ⟨⟨hs, hw⟩, hxc, hxd⟩
    dsimp only at hs hw hxc hxd ⊢
    obtain ⟨hx0, hx1⟩ := coord_le_of_mem_closure_box hxc
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : x 1 = L / 2 + s := by rw [h]; simp only [facePt_one]
      have hs0 : s = 0 := le_antisymm (by linarith) hs.1
      have := hxd w hw
      rw [h, hs0, add_zero, sub_self, norm_zero] at this
      linarith
    · have h0 : x 0 = 2 * (L / 2) - w.1 := by rw [h, coordReflect_apply_self, facePt_zero]
      have := hkc w hw
      linarith
  have hcont : ContinuousOn (fun q : (ℝ × (ℝ × ℝ)) × R3 =>
      Δ (fun y => kerG (L / 2) (L / 2) ψ (q.1, y)) q.2) C := fun q hq =>
    (continuousAt_laplacian_param (contDiffAt_kerG hψ (hne q hq).1 (hne q hq).2)).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hCc.exists_bound_of_continuousOn hcont
  refine ⟨(2 * Real.pi)⁻¹ * max M₀ 0, by positivity, fun g hg hgc hgk s hs x hx => ?_⟩
  have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hx1 := coord_one_le_of_mem_box hx
  have hgI : Integrable (fun w => |g w| * max M₀ 0) :=
    ((hg.continuous.integrable_of_hasCompactSupport hgc).abs).mul_const _
  have hIg : 0 ≤ ∫ w, |g w| := integral_nonneg fun _ => abs_nonneg _
  by_cases hnear : ∃ w ∈ k, ‖x - facePt (L / 2) w‖ < δ
  · obtain ⟨w, hw, hd⟩ := hnear
    have hev : ψ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
        continuous_const).mem_nhds hd] with y hy using hψ1 y w hw hy
    rw [lapR_liftS_eq_zero hs.1 hgc hg hψ hx1 hev, abs_zero]
    positivity
  push Not at hnear
  have hxK : x ∈ K := ⟨subset_closure hx, hnear⟩
  rw [lapR_eq_laplacian ((contDiff_liftS hs.1 hgc hg hψ).of_le (by simp))]
  have hxb : x ∈ belowPoles (L / 2) s := show x 1 < L / 2 + s by linarith [hs.1]
  set F : R3 → ℝ × ℝ → ℝ := fun y w => ψ y * poissonIntegrand (L / 2) (L / 2) s g y w
  have hF : ContDiffOn ℝ ∞ (Function.uncurry F) (belowPoles (L / 2) s ×ˢ tsupport g) :=
    (hψ.comp contDiff_fst).contDiffOn.mul (contDiffOn_poissonIntegrand _ _ _ hg _)
  have hev : liftS (L / 2) (L / 2) s g ψ =ᶠ[𝓝 x]
      ((2 * Real.pi)⁻¹ • fun y => ∫ w in tsupport g, F y w) := by
    filter_upwards [cutS_eventuallyEq_one hs.1 (show x 1 < L / 2 + s / 4 by linarith [hs.1])]
      with y h2
    simp only [liftS, Pi.smul_apply, smul_eq_mul, F]
    rw [h2, edgePoisson_eq_setIntegral, integral_const_mul]; ring
  have hU := contDiffOn_param_integral (isOpen_belowPoles (L / 2) s) hgc hF
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds, InnerProductSpace.laplacian_smul _
    ((hU.contDiffAt ((isOpen_belowPoles (L / 2) s).mem_nhds hxb)).of_le (by simp)),
    laplacian_param_integral (isOpen_belowPoles (L / 2) s) hgc hF hxb]
  have hpt : ∀ w ∈ tsupport g, Δ (fun y => F y w) x =
      g w * Δ (fun y => kerG (L / 2) (L / 2) ψ ((s, w), y)) x := by
    intro w hw
    have hq : ((s, w), x) ∈ C := ⟨⟨hsI, hgk hw⟩, hxK⟩
    have hfun : (fun y => F y w) = g w • fun y => kerG (L / 2) (L / 2) ψ ((s, w), y) := by
      funext y; simp only [F, poissonIntegrand, kerG, Pi.smul_apply, smul_eq_mul]; ring
    have hca : ContDiffAt ℝ 2 (fun y => kerG (L / 2) (L / 2) ψ ((s, w), y)) x :=
      ((contDiffAt_kerG hψ (hne _ hq).1 (hne _ hq).2).comp x
        (by fun_prop : ContDiff ℝ ∞ fun y : R3 => ((s, w), y)).contDiffAt).of_le (by simp)
    rw [hfun, InnerProductSpace.laplacian_smul _ hca, smul_eq_mul]
  have hbd : ‖∫ w in tsupport g, Δ (fun y => F y w) x‖ ≤
      ∫ w in tsupport g, |g w| * max M₀ 0 := by
    refine norm_integral_le_of_norm_le hgI.integrableOn
      ((ae_restrict_mem (isClosed_tsupport g).measurableSet).mono fun w hw => ?_)
    rw [hpt w hw, Real.norm_eq_abs, abs_mul]
    have hq : ((s, w), x) ∈ C := ⟨⟨hsI, hgk hw⟩, hxK⟩
    have := hM₀ _ hq
    rw [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_left (this.trans (le_max_left _ _)) (abs_nonneg _)
  have hset : ∫ w in tsupport g, |g w| * max M₀ 0 = (∫ w, |g w|) * max M₀ 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
      simp [image_eq_zero_of_notMem_tsupport hw], integral_mul_const]
  rw [smul_eq_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  rw [← Real.norm_eq_abs]
  calc (2 * Real.pi)⁻¹ * ‖∫ w in tsupport g, Δ (fun y => F y w) x‖ ≤
      (2 * Real.pi)⁻¹ * ((∫ w, |g w|) * max M₀ 0) := by
        rw [← hset]; gcongr
    _ = _ := by ring

open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D in
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D in
theorem continuous_lapR {v : R3 → ℝ} (hv : ContDiff ℝ 2 v) : Continuous (lapR v) := by
  have hgv : ∀ j, ContDiff ℝ 1 (fun z => gradVec v z j) := fun j =>
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
      (contDiff_succ_iff_fderiv.mp hv).2.2
  unfold lapR
  exact continuous_finsetSum _ fun j _ => continuous_gradVec_coord_h1 (hgv j) j

open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D in
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D in
/-- **Step 3b.** The second interior term of `pairing_one_eq_face_sub_interior` for the explicit
lift is `≤ K ‖g‖_{L¹} ‖Δh‖_{L²(Q)}`, uniformly in the pole height `s ∈ (0, 1]`, for data `g`
supported in a fixed compact face patch `k` off the Neumann face. -/
theorem exists_abs_interior_liftS_le {L c_min C_max δ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hA : ∀ i j : Fin 3, Continuous (fun x => isoMat3 (fun _ => 1) x i j))
    (hE : IsAnisoElliptic c_min C_max (isoMat3 fun _ => 1))
    {k : Set (ℝ × ℝ)} (hk : IsCompact k) (hkc : ∀ w ∈ k, w.1 < L / 2) (hδ : 0 < δ)
    {ψ : R3 → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ1 : ∀ y, ∀ w ∈ k, ‖y - facePt (L / 2) w‖ < δ → ψ y = 1) :
    ∃ K, 0 ≤ K ∧ ∀ g : ℝ × ℝ → ℝ, ∀ (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g),
      tsupport g ⊆ k → ∀ s (hs : s ∈ Set.Ioc (0 : ℝ) 1), ∀ h : R3 → ℝ, ContDiff ℝ 2 h →
        |∫ x, lapR h x * (((weakAnisoDirichletLift hL hc_min hA hE
            (embH1 L hL (liftS (L / 2) (L / 2) s g ψ)
              (((contDiff_liftS hs.1 hgc hg hψ).of_le (by simp) : ContDiff ℝ 2 _).of_le
                (by norm_num))) -
            embH1 L hL (liftS (L / 2) (L / 2) s g ψ)
              (((contDiff_liftS hs.1 hgc hg hψ).of_le (by simp) : ContDiff ℝ 2 _).of_le
                (by norm_num))).1 x : EuclideanSpace ℝ (Fin 4)) 0) ∂(μBox3 L)| ≤
          K * (∫ w, |g w|) * √(∫ x in boxSetND b3 L, lapR h x ^ 2) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_lapR_liftS_le hk hkc hδ hψ hψ1
  set V := (volume (boxSetND b3 L)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨L ^ 2 / (12 * c_min) * √V * M, by positivity, fun g hg hgc hgk s hs h hh => ?_⟩
  have hv : ContDiff ℝ 2 (liftS (L / 2) (L / 2) s g ψ) :=
    (contDiff_liftS hs.1 hgc hg hψ).of_le (by simp)
  have h1 := abs_interior_le hL hc_min hA hE hv (continuous_lapR hh)
  have hi : ∀ {f : R3 → ℝ}, Continuous f → IntegrableOn f (boxSetND b3 L) := fun hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have hIg : 0 ≤ ∫ w, |g w| := integral_nonneg fun _ => abs_nonneg _
  have h2 : √(∫ x in boxSetND b3 L, lapR (liftS (L / 2) (L / 2) s g ψ) x ^ 2) ≤
      √V * (M * ∫ w, |g w|) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ M * ∫ w, |g w|), ← Real.sqrt_mul hV]
    refine Real.sqrt_le_sqrt ?_
    have hfin : volume (boxSetND b3 L) ≠ ⊤ :=
      (measure_mono (boxSetND_subset_closedBox3 L)).trans_lt
        (isCompact_closedBox3 L).measure_lt_top |>.ne
    calc ∫ x in boxSetND b3 L, lapR (liftS (L / 2) (L / 2) s g ψ) x ^ 2 ≤
        ∫ x in boxSetND b3 L, (M * ∫ w, |g w|) ^ 2 := by
          refine setIntegral_mono_on (hi ((continuous_lapR hv).pow 2))
            (integrableOn_const hfin) (measurableSet_boxSetND b3 L) fun x hx => ?_
          have := hM g hg hgc hgk s hs x hx
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = V * (M * ∫ w, |g w|) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul]; rfl
  calc _ ≤ L ^ 2 / (12 * c_min) * √(∫ x in boxSetND b3 L, lapR h x ^ 2) *
        √(∫ x in boxSetND b3 L, lapR (liftS (L / 2) (L / 2) s g ψ) x ^ 2) := h1
    _ ≤ L ^ 2 / (12 * c_min) * √(∫ x in boxSetND b3 L, lapR h x ^ 2) * (√V * (M * ∫ w, |g w|)) := by
        gcongr
    _ = _ := by ring

end Interior

end MathlibExt.Analysis.Scattering.EdgeDtNKernel3D
