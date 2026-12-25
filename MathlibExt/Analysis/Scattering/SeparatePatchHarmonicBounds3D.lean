/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D

/-!
# Interior derivative bounds for harmonic functions (SS4c)

Rung SS4c of the separate-patch stability plan (`ah106a-adjface/sep-stab/ss4/STATUS_SS4.md`).
The cone chain of SS4 runs through balls whose radius goes to `0` with the edge scale `t`, so its
`C^k` bounds must be explicit in the radius. Here they come from the mean value identity with
the radial bump `radK s` of `WeylLemmaBall`, by scaling from `radK 1`.

* `harmonic_mean_radK`: `∫ radK s (y) U (z - y) dy = (∫ radK s) U z`.
* `abs_le_of_harmonic`: `|U z| ≤ (radInt s³)⁻¹ ∫_{B̄(z,s)} |U|`.
* `norm_fderiv_le_of_harmonic`: `‖DU(x)‖ ≤ radLip / (radInt s⁴) ∫_{B̄(x,2s)} |U|`.
* **`norm_iteratedFDeriv_le_of_harmonic`**: `|U| ≤ M` on `B̄(x,r)` gives
  `‖D^k U(x)‖ ≤ (6 hGrad k / r)^k M`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
open _root_.InnerProductSpace Laplacian
open MathlibExt.Analysis.PDE.WeylLemmaBall
open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D
open MathlibExt.Analysis.PDE.SchrodingerCarleman3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## The radial bump at scale `s` -/

theorem radK_eq_comp (s : ℝ) (hs : 0 < s) (y : R3) : radK s y = radK 1 (s⁻¹ • y) := by
  unfold radK
  congr 1
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, mul_pow, one_pow, div_one]
  field_simp

/-- `∫ radK 1`. -/
def radInt : ℝ := ∫ y : R3, radK 1 y

theorem radInt_pos : 0 < radInt := integral_radK_pos one_pos

theorem integral_radK_eq (s : ℝ) (hs : 0 < s) : ∫ y : R3, radK s y = s ^ 3 * radInt := by
  rw [show (fun y : R3 => radK s y) = fun y => radK 1 (s⁻¹ • y) from funext (radK_eq_comp s hs),
    Measure.integral_comp_inv_smul_of_nonneg volume (fun y : R3 => radK 1 y) hs.le]
  simp [radInt, finrank_euclideanSpace]

theorem exists_lipschitz_radK : ∃ C, LipschitzWith C (radK (d := 3) 1) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (hasCompactSupport_radK one_pos)
    (contDiff_radK (n := 1) 1) one_ne_zero

/-- A Lipschitz constant of `radK 1`. -/
def radLip : ℝ := (Classical.choose exists_lipschitz_radK : NNReal)

theorem radLip_nonneg : 0 ≤ radLip := NNReal.coe_nonneg _

theorem abs_radK_sub_le (s : ℝ) (hs : 0 < s) (a b : R3) :
    |radK s a - radK s b| ≤ radLip / s * ‖a - b‖ := by
  have h := (Classical.choose_spec exists_lipschitz_radK).dist_le_mul (s⁻¹ • a) (s⁻¹ • b)
  rw [radK_eq_comp s hs a, radK_eq_comp s hs b]
  rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hs] at h
  calc _ ≤ _ := h
    _ = radLip / s * ‖a - b‖ := by rw [radLip]; ring

theorem radK_le_one (s : ℝ) (y : R3) : radK s y ≤ 1 := Real.smoothTransition.le_one _

theorem continuous_radK (s : ℝ) : Continuous (radK (d := 3) s) :=
  (contDiff_radK (n := 0) s).continuous

/-! ## The mean value identity and the sup bound -/

section MeanValue

variable {U : R3 → ℝ} {V : Set R3}

theorem harmonicOnNhd_of (hU : ContDiff ℝ ∞ U) (hV : IsOpen V) (hΔ : ∀ x ∈ V, Δ U x = 0) :
    HarmonicOnNhd U V := fun x hx =>
  ⟨hU.contDiffAt.of_le (by simp), Filter.mem_of_superset (hV.mem_nhds hx) fun y hy => hΔ y hy⟩

theorem integrable_radK_mul (hU : Continuous U) (s : ℝ) (hs : 0 < s) (z : R3) :
    Integrable (fun y => radK s y * U (z - y)) := by
  refine ((continuous_radK s).mul (hU.comp (continuous_const.sub continuous_id))
    ).integrable_of_hasCompactSupport ?_
  exact (hasCompactSupport_radK hs).mul_right

/-- **Mean value with the radial bump.** -/
theorem harmonic_mean_radK (hU : ContDiff ℝ ∞ U) (hV : IsOpen V) (hΔ : ∀ x ∈ V, Δ U x = 0)
    {z : R3} {s : ℝ} (hs : 0 < s) (hball : closedBall z s ⊆ V) :
    ∫ y, radK s y * U (z - y) = (∫ y : R3, radK s y) * U z := by
  have h := integral_radK_mul_sub_eq_zero hV (hU.contDiffOn.of_le (by simp))
    (harmonicOnNhd_of hU hV hΔ) hs hball
  have hi1 := integrable_radK_mul hU.continuous s hs z
  have hi2 : Integrable (fun y : R3 => radK s y * U z) :=
    ((continuous_radK s).mul continuous_const).integrable_of_hasCompactSupport
      (hasCompactSupport_radK hs).mul_right
  simp only [mul_sub] at h
  rw [integral_sub hi1 hi2, integral_mul_const] at h
  linarith

/-- The mean value in the variable of `U`. -/
theorem harmonic_mean_radK' (hU : ContDiff ℝ ∞ U) (hV : IsOpen V) (hΔ : ∀ x ∈ V, Δ U x = 0)
    {z : R3} {s : ℝ} (hs : 0 < s) (hball : closedBall z s ⊆ V) :
    ∫ w, radK s (z - w) * U w = s ^ 3 * radInt * U z := by
  rw [← integral_radK_eq s hs, ← harmonic_mean_radK hU hV hΔ hs hball]
  have := integral_sub_left_eq_self (fun w : R3 => radK s (z - w) * U w) (volume : Measure R3) z
  simp only [sub_sub_cancel] at this
  exact this.symm

theorem radK_eq_zero_of_far {s : ℝ} (hs : 0 < s) {z w : R3} (h : s ≤ dist w z) :
    radK s (z - w) = 0 := by
  refine radK_eq_zero hs ?_
  rw [← dist_eq_norm, dist_comm]; exact h

/-- **Sup bound.** `|U z| ≤ (radInt s³)⁻¹ ∫_{B̄(z,s)} |U|`. -/
theorem abs_le_of_harmonic (hU : ContDiff ℝ ∞ U) (hV : IsOpen V) (hΔ : ∀ x ∈ V, Δ U x = 0)
    {z : R3} {s : ℝ} (hs : 0 < s) (hball : closedBall z s ⊆ V) :
    |U z| ≤ (s ^ 3 * radInt)⁻¹ * ∫ w in closedBall z s, |U w| := by
  have hc : 0 < s ^ 3 * radInt := mul_pos (pow_pos hs 3) radInt_pos
  have hmv := harmonic_mean_radK' hU hV hΔ hs hball
  have hint : IntegrableOn (fun w => |U w|) (closedBall z s) :=
    (hU.continuous.abs.continuousOn).integrableOn_compact (isCompact_closedBall z s)
  have hle : |∫ w, radK s (z - w) * U w| ≤ ∫ w in closedBall z s, |U w| := by
    rw [← integral_indicator measurableSet_closedBall]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun w => abs_nonneg _)
      (hint.integrable_indicator measurableSet_closedBall)
      (Eventually.of_forall fun w => ?_))
    beta_reduce
    by_cases hw : w ∈ closedBall z s
    · rw [indicator_of_mem hw, abs_mul]
      have h0 : 0 ≤ radK s (z - w) := radK_nonneg s _
      rw [abs_of_nonneg h0]
      exact mul_le_of_le_one_left (abs_nonneg _) (radK_le_one s _)
    · rw [indicator_of_notMem hw, radK_eq_zero_of_far hs (le_of_lt (not_le.1 hw)), zero_mul,
        abs_zero]
  rw [hmv, abs_mul, abs_of_pos hc] at hle
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  linarith

theorem integrable_radK_sub_mul (hU : Continuous U) {s : ℝ} (hs : 0 < s) (z : R3) :
    Integrable (fun w => radK s (z - w) * U w) := by
  refine (((continuous_radK s).comp (continuous_const.sub continuous_id)).mul
    hU).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall z s) fun w hw => ?_
  rw [mem_closedBall, not_le] at hw
  change radK s (z - w) * U w = 0
  rw [radK_eq_zero_of_far hs hw.le, zero_mul]

/-- **Gradient bound.** `‖DU(x)‖ ≤ radLip / (s⁴ radInt) ∫_{B̄(x,2s)} |U|`. -/
theorem norm_fderiv_le_of_harmonic (hU : ContDiff ℝ ∞ U) (hV : IsOpen V)
    (hΔ : ∀ x ∈ V, Δ U x = 0) {x : R3} {s : ℝ} (hs : 0 < s) (hball : closedBall x (2 * s) ⊆ V) :
    ‖fderiv ℝ U x‖ ≤ radLip / (s ^ 4 * radInt) * ∫ w in closedBall x (2 * s), |U w| := by
  set I := ∫ w in closedBall x (2 * s), |U w| with hI
  have hc : 0 < s ^ 3 * radInt := mul_pos (pow_pos hs 3) radInt_pos
  have hint : IntegrableOn (fun w => |U w|) (closedBall x (2 * s)) :=
    (hU.continuous.abs.continuousOn).integrableOn_compact (isCompact_closedBall x _)
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_closedBall fun _ _ => abs_nonneg _
  have hC0 : 0 ≤ radLip / (s ^ 4 * radInt) * I :=
    mul_nonneg (div_nonneg radLip_nonneg (mul_pos (pow_pos hs 4) radInt_pos).le) hI0
  refine norm_fderiv_le_of_lip' ℝ hC0 ?_
  filter_upwards [ball_mem_nhds x hs] with z hz
  have hzx : dist z x < s := hz
  have hbz : closedBall z s ⊆ V := fun w hw => hball (by
    rw [mem_closedBall] at hw ⊢
    linarith [dist_triangle w z x])
  have hbx : closedBall x s ⊆ V := (closedBall_subset_closedBall (by linarith)).trans hball
  have hmz := harmonic_mean_radK' hU hV hΔ hs hbz
  have hmx := harmonic_mean_radK' hU hV hΔ hs hbx
  have hdiff : s ^ 3 * radInt * (U z - U x) =
      ∫ w, (radK s (z - w) - radK s (x - w)) * U w := by
    simp only [sub_mul]
    rw [integral_sub (integrable_radK_sub_mul hU.continuous hs z)
      (integrable_radK_sub_mul hU.continuous hs x), hmz, hmx]
    ring
  have hle : |∫ w, (radK s (z - w) - radK s (x - w)) * U w| ≤
      radLip / s * ‖z - x‖ * I := by
    rw [hI, ← integral_const_mul, ← integral_indicator measurableSet_closedBall]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun w => abs_nonneg _)
      (IntegrableOn.integrable_indicator (hint.const_mul (radLip / s * ‖z - x‖))
        measurableSet_closedBall)
      (Eventually.of_forall fun w => ?_))
    · beta_reduce
      by_cases hw : w ∈ closedBall x (2 * s)
      · rw [indicator_of_mem hw, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have := abs_radK_sub_le s hs (z - w) (x - w)
        rwa [sub_sub_sub_cancel_right] at this
      · have hwf : 2 * s < dist w x := not_le.1 hw
        have h1 : s ≤ dist w z := by linarith [dist_triangle w z x]
        have h2 : s ≤ dist w x := by linarith
        rw [indicator_of_notMem hw, radK_eq_zero_of_far hs h1, radK_eq_zero_of_far hs h2,
          sub_zero, zero_mul, abs_zero]
  rw [← hdiff, abs_mul, abs_of_pos hc] at hle
  rw [Real.norm_eq_abs]
  have hs4 : s ^ 4 * radInt = s * (s ^ 3 * radInt) := by ring
  rw [hs4, div_mul_eq_div_div, show radLip / s / (s ^ 3 * radInt) * I * ‖z - x‖ =
    (radLip / s * ‖z - x‖ * I) / (s ^ 3 * radInt) by ring, le_div_iff₀ hc]
  linarith

end MeanValue

/-! ## Higher derivatives -/

theorem fderiv_apply_eq_sum_pd {U : R3 → ℝ} (y v : R3) :
    fderiv ℝ U y v = ∑ i : Fin 3, v i * pd U i y := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp [map_sum, map_smul, pd, eb]

/-- `‖D^{k+1} U(x)‖ ≤ ∑ᵢ ‖D^k (∂ᵢ U)(x)‖`. -/
theorem norm_iteratedFDeriv_succ_le_sum_pd {U : R3 → ℝ} (hU : ContDiff ℝ ∞ U) (k : ℕ) (x : R3) :
    ‖iteratedFDeriv ℝ (k + 1) U x‖ ≤ ∑ i : Fin 3, ‖iteratedFDeriv ℝ k (pd U i) x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  rw [iteratedFDeriv_succ_apply_right]
  set v := m (Fin.last k)
  have hc : ContDiff ℝ ∞ (fun y => fderiv ℝ U y) := hU.fderiv_right (m := ∞) (by simp)
  rw [← iteratedFDeriv_clm_apply_const_apply hc (by exact_mod_cast le_top)]
  have hv : (fun y => fderiv ℝ U y v) = fun y => ∑ i ∈ Finset.univ, v i * pd U i y := by
    funext y; exact fderiv_apply_eq_sum_pd y v
  have hpd : ∀ i : Fin 3, ContDiff ℝ ∞ (pd U i) := fun i => contDiff_pd_top hU i
  rw [hv, iteratedFDeriv_sum (fun i _ => (contDiff_const.mul (hpd i)).of_le (by simp))]
  have hterm : ∀ i : Fin 3, iteratedFDeriv ℝ k (fun y => v i * pd U i y) x =
      v i • iteratedFDeriv ℝ k (pd U i) x := fun i => by
    have := iteratedFDeriv_const_smul_apply' (a := v i) (i := k)
      ((hpd i).contDiffAt.of_le (by simp) : ContDiffAt ℝ k (pd U i) x)
    simpa only [smul_eq_mul] using this
  rw [Finset.sum_apply]
  simp only [hterm]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  have hprod : ∏ i : Fin (k + 1), ‖m i‖ = (∏ i : Fin k, ‖Fin.init m i‖) * ‖v‖ := by
    rw [Fin.prod_univ_castSucc]; rfl
  rw [hprod, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  have h1 : ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i
  have h2 := (iteratedFDeriv ℝ k (pd U i) x).le_opNorm (Fin.init m)
  have h3 : 0 ≤ ∏ i : Fin k, ‖Fin.init m i‖ := by positivity
  calc ‖v i‖ * ‖iteratedFDeriv ℝ k (pd U i) x (Fin.init m)‖
      ≤ ‖v‖ * (‖iteratedFDeriv ℝ k (pd U i) x‖ * ∏ i : Fin k, ‖Fin.init m i‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

/-- The volume of the unit ball of `ℝ³`. -/
def unitVol : ℝ := volume.real (ball (0 : R3) 1)

theorem unitVol_nonneg : 0 ≤ unitVol := measureReal_nonneg

theorem volume_real_closedBall (x : R3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r ^ 3 * unitVol := by
  rw [measureReal_def, Measure.addHaar_closedBall volume x hr, finrank_euclideanSpace,
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr 3)]
  rfl

/-- The gradient constant: `‖DU(x)‖ ≤ gradC M / s` when `|U| ≤ M` on `B̄(x, 2s)`. -/
def gradC : ℝ := 8 * radLip * unitVol / radInt

theorem gradC_nonneg : 0 ≤ gradC :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) radLip_nonneg) unitVol_nonneg) radInt_pos.le

theorem norm_fderiv_le_of_harmonic_sup {U : R3 → ℝ} {V : Set R3} (hU : ContDiff ℝ ∞ U)
    (hV : IsOpen V) (hΔ : ∀ x ∈ V, Δ U x = 0) {x : R3} {s M : ℝ} (hs : 0 < s)
    (hball : closedBall x (2 * s) ⊆ V) (hM : ∀ y ∈ closedBall x (2 * s), |U y| ≤ M) :
    ‖fderiv ℝ U x‖ ≤ gradC * M / s := by
  have h := norm_fderiv_le_of_harmonic hU hV hΔ hs hball
  have hI : ∫ w in closedBall x (2 * s), |U w| ≤ M * volume.real (closedBall x (2 * s)) := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := closedBall x (2 * s))
      (f := fun w => |U w|) measure_closedBall_lt_top (C := M) fun y hy => by
        rw [Real.norm_eq_abs, abs_abs]; exact hM y hy
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at this)
  rw [volume_real_closedBall x (by linarith)] at hI
  have hc : 0 ≤ radLip / (s ^ 4 * radInt) :=
    div_nonneg radLip_nonneg (mul_pos (pow_pos hs 4) radInt_pos).le
  refine h.trans ((mul_le_mul_of_nonneg_left hI hc).trans (le_of_eq ?_))
  have := radInt_pos.ne'
  rw [gradC]
  field_simp
  ring

theorem abs_pd_le_norm_fderiv (U : R3 → ℝ) (i : Fin 3) (y : R3) :
    |pd U i y| ≤ ‖fderiv ℝ U y‖ := by
  have h := (fderiv ℝ U y).le_opNorm (eb i)
  have he : ‖eb i‖ = 1 := by simp [eb, PiLp.norm_single]
  calc |pd U i y| = ‖fderiv ℝ U y (eb i)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ U y‖ * ‖eb i‖ := h
    _ = _ := by rw [he, mul_one]

/-- **Interior `C^k` bound.** For `U` smooth and harmonic on `V ⊇ B̄(x, r)` with `|U| ≤ M` there,
`‖D^k U(x)‖ ≤ (6 gradC (k+1) / r)^k M`. -/
theorem norm_iteratedFDeriv_le_of_harmonic {V : Set R3} (hV : IsOpen V) (k : ℕ) :
    ∀ {U : R3 → ℝ}, ContDiff ℝ ∞ U → (∀ x ∈ V, Δ U x = 0) → ∀ {x : R3} {r M : ℝ}, 0 < r →
      closedBall x r ⊆ V → (∀ y ∈ closedBall x r, |U y| ≤ M) →
      ‖iteratedFDeriv ℝ k U x‖ ≤ (6 * gradC * (k + 1) / r) ^ k * M := by
  induction k with
  | zero =>
    intro U hU hΔ x r M hr hball hM
    rw [norm_iteratedFDeriv_zero, pow_zero, one_mul, Real.norm_eq_abs]
    exact hM x (mem_closedBall_self hr.le)
  | succ k ih =>
    intro U hU hΔ x r M hr hball hM
    have hk2 : (0 : ℝ) < k + 2 := by positivity
    set r' := r * (k + 1) / (k + 2) with hr'
    have hr'0 : 0 < r' := by rw [hr']; positivity
    set s := r / (2 * (k + 2)) with hsdef
    have hs : 0 < s := by rw [hsdef]; positivity
    have hrr : r' + 2 * s = r := by rw [hr', hsdef]; field_simp; ring
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x (mem_closedBall_self hr.le))
    set M' := gradC * M / s with hM'
    have hb' : closedBall x r' ⊆ V := (closedBall_subset_closedBall (by linarith)).trans hball
    have hpdM : ∀ i : Fin 3, ∀ y ∈ closedBall x r', |pd U i y| ≤ M' := fun i y hy => by
      have hsub : closedBall y (2 * s) ⊆ closedBall x r := fun w hw => by
        rw [mem_closedBall] at hw hy ⊢
        linarith [dist_triangle w y x]
      exact (abs_pd_le_norm_fderiv U i y).trans
        (norm_fderiv_le_of_harmonic_sup hU hV hΔ hs (hsub.trans hball) fun w hw => hM w (hsub hw))
    have hpd : ∀ i : Fin 3, ‖iteratedFDeriv ℝ k (pd U i) x‖ ≤
        (6 * gradC * (k + 1) / r') ^ k * M' := fun i =>
      ih (contDiff_pd_top hU i) (fun y hy => laplacian_pd_eq_zero hU hV hΔ i hy) hr'0 hb'
        (hpdM i)
    refine (norm_iteratedFDeriv_succ_le_sum_pd hU k x).trans ?_
    rw [Fin.sum_univ_three]
    have heq : (6 * gradC * (k + 1) / r') ^ k * M' * 3 =
        (6 * gradC * ((k + 1 : ℕ) + 1) / r) ^ (k + 1) * M := by
      have hr0 := hr.ne'
      have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2' : (k : ℝ) + 2 ≠ 0 := by positivity
      have e1 : 6 * gradC * (k + 1) / r' = 6 * gradC * (k + 2) / r := by
        rw [hr']; field_simp
      have e2 : M' = gradC * M * (2 * (k + 2)) / r := by
        rw [hM', hsdef]; field_simp
      rw [e1, e2, pow_succ]
      push_cast
      ring
    linarith [hpd 0, hpd 1, hpd 2]

/-- **`L¹ ≤ √(vol · L²)` on a closed ball** (by `|U| ≤ (U²/λ + λ)/2`). -/
theorem integral_abs_le_sqrt {U : R3 → ℝ} (hU : Continuous U) (z : R3) (s : ℝ) :
    ∫ w in closedBall z s, |U w| ≤
      Real.sqrt (volume.real (closedBall z s) * ∫ w in closedBall z s, U w ^ 2) := by
  set I := ∫ w in closedBall z s, U w ^ 2 with hI
  set Vb := volume.real (closedBall z s) with hVb
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _
  have hV0 : 0 ≤ Vb := measureReal_nonneg
  have hiA : IntegrableOn (fun w => |U w|) (closedBall z s) :=
    hU.abs.continuousOn.integrableOn_compact (isCompact_closedBall z s)
  have hiS : IntegrableOn (fun w => U w ^ 2) (closedBall z s) :=
    (hU.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall z s)
  have hlam : ∀ l : ℝ, 0 < l → ∫ w in closedBall z s, |U w| ≤ (I / l + l * Vb) / 2 := by
    intro l hl
    have hpt : ∀ w, |U w| ≤ (U w ^ 2 / l + l) / 2 := fun w => by
      have : 0 ≤ (|U w| - l) ^ 2 := sq_nonneg _
      rw [div_add' _ _ _ hl.ne', div_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_abs (U w)]
    have hiR : IntegrableOn (fun w => (U w ^ 2 / l + l) / 2) (closedBall z s) :=
      ((hiS.div_const l).add (integrableOn_const measure_closedBall_lt_top.ne)).div_const 2
    refine (setIntegral_mono_on hiA hiR measurableSet_closedBall fun w _ => hpt w).trans
      (le_of_eq ?_)
    rw [integral_div, integral_add (hiS.div_const l) (integrableOn_const
      measure_closedBall_lt_top.ne), integral_div, setIntegral_const, smul_eq_mul]
    rw [← hI, ← hVb]; ring
  rcases hI0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := hlam (2 * δ / (Vb + 1)) (by positivity)
    rw [← h0, zero_div, zero_add] at this
    refine this.trans ?_
    rw [zero_add, show 2 * δ / (Vb + 1) * Vb / 2 = δ * (Vb / (Vb + 1)) by ring]
    exact mul_le_of_le_one_right hδ.le ((div_le_one (by linarith)).2 (by linarith))
  · rcases hV0.eq_or_lt with hv | hvpos
    · have : ∫ w in closedBall z s, |U w| ≤ 0 := by
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        have key : I / (I / δ) = δ := by field_simp
        have := hlam (I / δ) (by positivity)
        rw [key, ← hv, mul_zero, add_zero] at this
        linarith
      exact this.trans (Real.sqrt_nonneg _)
    · have hl : 0 < Real.sqrt (I / Vb) := Real.sqrt_pos.2 (div_pos hpos hvpos)
      refine (hlam _ hl).trans (le_of_eq ?_)
      have hsq := Real.sq_sqrt (div_pos hpos hvpos).le
      have hsq2 := Real.sq_sqrt (mul_pos hvpos hpos).le
      have hprod : Real.sqrt (I / Vb) * Vb = Real.sqrt (Vb * I) := by
        have h0 : 0 ≤ Real.sqrt (I / Vb) * Vb := mul_nonneg hl.le hvpos.le
        rw [← Real.sqrt_sq h0]
        congr 1
        rw [mul_pow, hsq]
        field_simp
      have hdiv : I / Real.sqrt (I / Vb) = Real.sqrt (Vb * I) := by
        rw [div_eq_iff hl.ne', ← hprod, mul_assoc, mul_comm Vb, ← mul_assoc, ← sq, hsq]
        field_simp
      rw [hdiv, hprod]; ring

end MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D
