/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D

/-!
# Pointwise smallness at the face points near the edge (SS4e, part 2, harmonic core)

Rung SS4e of the separate-patch stability plan (`ah106a-adjface/sep-stab/ss4/S4E_PLAN.md`).
`D` is harmonic and bounded by `K` on the box `edgeBox L w lo hi h`
`= {|x₀ - L/2| < w, lo < x₁ < hi, |x₂| < h}` and has `∫ D² ≤ δ` on the S4d ball
`B̄(q - (u/8) e₀, u/80)`, `q₀ = L/2`. For every face point `y` (`y₀ = L/2`) with `y₁ + a ≤ hi`
the cone of depth `Dc = u/16` with apex `y + a e₁`, axis `-e₁`, and the straight chains to its
start balls lie in the box, so `abs_le_of_cone_chain` gives the same bound at every such `y`,
with the fixed chain length `edgeSteps L u`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
open _root_.InnerProductSpace Laplacian
open MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D
open MathlibExt.Analysis.Scattering.ShrinkingBallChain3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D
open MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The box `{|x₀ - L/2| < w, lo < x₁ < hi, |x₂| < h}`. -/
def edgeBox (L w lo hi h : ℝ) : Set R3 :=
  {x | |x 0 - L / 2| < w ∧ lo < x 1 ∧ x 1 < hi ∧ |x 2| < h}

theorem isOpen_edgeBox (L w lo hi h : ℝ) : IsOpen (edgeBox L w lo hi h) := by
  have c : ∀ i : Fin 3, Continuous fun x : R3 => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (((isOpen_lt ((c 0).sub continuous_const).abs continuous_const).inter
    (isOpen_lt continuous_const (c 1))).inter (isOpen_lt (c 1) continuous_const)).inter
    (isOpen_lt (c 2).abs continuous_const) |>.preimage continuous_id |> fun h => by
      simpa [edgeBox, ofPred_and, inter_assoc] using h

theorem abs_coord_sub_le {x c : R3} {r : ℝ} (hx : x ∈ closedBall c r) (i : Fin 3) :
    |x i - c i| ≤ r := by
  have := PiLp.norm_apply_le (x - c) i
  rw [mem_closedBall, dist_eq_norm] at hx
  simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
  linarith

theorem closedBall_subset_edgeBox {L w lo hi h r : ℝ} {c : R3} (h0 : |c 0 - L / 2| + r < w)
    (h1 : lo < c 1 - r) (h1' : c 1 + r < hi) (h2 : |c 2| + r < h) :
    closedBall c r ⊆ edgeBox L w lo hi h := by
  intro x hx
  have e0 := abs_coord_sub_le hx 0
  have e1 := abs_coord_sub_le hx 1
  have e2 := abs_coord_sub_le hx 2
  rw [abs_le] at e1
  refine ⟨?_, by linarith, by linarith, ?_⟩
  · calc |x 0 - L / 2| = |(x 0 - c 0) + (c 0 - L / 2)| := by ring_nf
      _ ≤ |x 0 - c 0| + |c 0 - L / 2| := abs_add_le _ _
      _ < w := by linarith
  · calc |x 2| = |(x 2 - c 2) + c 2| := by ring_nf
      _ ≤ |x 2 - c 2| + |c 2| := abs_add_le _ _
      _ < h := by linarith

theorem coord_mem_uIcc_seg {a b s : R3} (hs : s ∈ segment ℝ a b) (i : Fin 3) :
    s i ∈ uIcc (a i) (b i) := by
  rw [← segment_eq_uIcc]
  obtain ⟨s', t', hs', ht', hst, rfl⟩ := hs
  exact ⟨s', t', hs', ht', hst, by simp⟩

/-- The fixed chain length. -/
def edgeSteps (L u : ℝ) : ℕ := ⌈2 * (4 * L + u) / (3 * u / 320)⌉₊ + 1

/-- The bound at depth `a` with chain length `N`, a priori bound `M` and data `δ`. -/
def edgeBound (a M δ : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  ((a / 5) ^ 3 * radInt)⁻¹ * Real.sqrt ((a / 5) ^ 3 * unitVol *
    (M * (δ / M) ^ (chainExponent ^ N * (a / (u / 16)) ^ depthExponent)))

/-- **Pointwise smallness at every face point next to the edge.** -/
theorem abs_le_at_edge {D : R3 → ℝ} (hD : ContDiff ℝ ∞ D) {L w lo hi h u K δ a : ℝ}
    (hL : 0 < L) (hu : 0 < u) (huL : u ≤ L) (hK : 0 < K)
    (hΔ : ∀ x ∈ edgeBox L w lo hi h, Δ D x = 0) (hbd : ∀ x ∈ edgeBox L w lo hi h, |D x| ≤ K)
    {q : R3} (hq0 : q 0 = L / 2) (hw : u / 8 + u / 20 < w) (hq1 : lo + u / 8 < q 1)
    (hq1' : q 1 + u / 20 < hi) (hq2 : |q 2| + u / 20 < h) (hqL1 : |q 1| ≤ L) (hqL2 : |q 2| ≤ L)
    (hdata : ∫ x in closedBall (q - (u / 8) • EuclideanSpace.single 0 1) (u / 80), D x ^ 2 ≤ δ)
    (hδ : 0 ≤ δ) (hδM : δ ≤ coneM K (u / 16)) (ha : 0 < a) (hau : a ≤ u / 16)
    {y : R3} (hy0 : y 0 = L / 2) (hy1 : lo + u / 8 < y 1) (hy1' : y 1 + a ≤ hi)
    (hy2 : |y 2| + u / 20 < h) (hyL1 : |y 1| ≤ L) (hyL2 : |y 2| ≤ L) :
    |D y| ≤ edgeBound a (coneM K (u / 16)) δ (edgeSteps L u) u := by
  set Dc := u / 16 with hDc
  have hDc0 : 0 < Dc := by positivity
  set e₁ : R3 := EuclideanSpace.single 1 1 with he₁
  set n : R3 := -e₁ with hn
  set p : R3 := y + a • e₁ with hp
  set a₀ : R3 := q - (u / 8) • EuclideanSpace.single 0 1 with ha₀
  have hn1 : ‖n‖ = 1 := by simp [hn, he₁]
  have hpt : ∀ s : ℝ, ∀ i : Fin 3, (p + s • n) i = y i + (a - s) * (if i = 1 then 1 else 0) := by
    intro s i
    fin_cases i <;> simp [hp, hn, he₁]; ring
  have hpt0 : ∀ s, (p + s • n) 0 = L / 2 := fun s => by rw [hpt]; simp [hy0]
  have hpt1 : ∀ s, (p + s • n) 1 = y 1 + a - s := fun s => by rw [hpt]; simp; ring
  have hpt2 : ∀ s, (p + s • n) 2 = y 2 := fun s => by rw [hpt]; simp
  have ha₀0 : a₀ 0 = L / 2 - u / 8 := by simp [ha₀, hq0]
  have ha₀1 : a₀ 1 = q 1 := by simp [ha₀]
  have ha₀2 : a₀ 2 = q 2 := by simp [ha₀]
  have hey : p + a • n = y := by simp [hp, hn]
  -- the cone lies in the box
  have hcone : ∀ s, 0 < s → s ≤ Dc → closedBall (p + s • n) (4 / 5 * s) ⊆
      edgeBox L w lo hi h := by
    intro s hs hsD
    refine closedBall_subset_edgeBox ?_ ?_ ?_ ?_
    · rw [hpt0, sub_self, abs_zero]; linarith
    · rw [hpt1]; linarith
    · rw [hpt1]; linarith
    · rw [hpt2]; linarith
  -- the straight chains lie in the box
  have hseg : ∀ s, 3 / 4 * Dc < s → s ≤ Dc → ∀ x ∈ segment ℝ a₀ (p + s • n),
      closedBall x (4 * (s / 5)) ⊆ edgeBox L w lo hi h := by
    intro s hs1 hs2 x hx
    have hs : 0 < s := by linarith
    have c0 := coord_mem_uIcc_seg hx 0
    have c1 := coord_mem_uIcc_seg hx 1
    have c2 := coord_mem_uIcc_seg hx 2
    rw [ha₀0, hpt0] at c0
    rw [ha₀1, hpt1] at c1
    rw [ha₀2, hpt2] at c2
    rw [mem_uIcc] at c0 c1 c2
    refine closedBall_subset_edgeBox ?_ ?_ ?_ ?_
    · have : |x 0 - L / 2| ≤ u / 8 := by
        rw [abs_le]; rcases c0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      linarith
    · rcases c1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    · rcases c1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    · have : |x 2| ≤ max |q 2| |y 2| := by
        rw [abs_le]
        rcases c2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;>
          linarith [neg_abs_le (q 2), le_abs_self (q 2), neg_abs_le (y 2), le_abs_self (y 2),
            le_max_left |q 2| |y 2|, le_max_right |q 2| |y 2|]
      rcases le_total |q 2| |y 2| with hm | hm
      · rw [max_eq_right hm] at this; linarith
      · rw [max_eq_left hm] at this; linarith
  -- the chain length
  have hlen : ∀ s, 3 / 4 * Dc < s → s ≤ Dc → ‖(p + s • n) - a₀‖ ≤
      (edgeSteps L u : ℝ) * (s / 5) := by
    intro s hs1 hs2
    have hs : 0 < s := by linarith
    refine (norm_le_two_supNorm3 _).trans ?_
    have hsup : supNorm3 ((p + s • n) - a₀) ≤ 4 * L + u := by
      unfold supNorm3
      simp only [PiLp.sub_apply, hpt0, hpt1, hpt2, ha₀0, ha₀1, ha₀2]
      refine max_le ?_ (max_le ?_ ?_)
      · rw [show L / 2 - (L / 2 - u / 8) = u / 8 by ring, abs_of_pos (by positivity)]; linarith
      · rw [abs_le] at hqL1 hyL1 ⊢; constructor <;> linarith
      · rw [abs_le] at hqL2 hyL2 ⊢; constructor <;> linarith
    have hN : 2 * (4 * L + u) / (3 * u / 320) ≤ (edgeSteps L u : ℝ) := by
      unfold edgeSteps; push_cast; linarith [Nat.le_ceil (2 * (4 * L + u) / (3 * u / 320))]
    have hN' : 2 * (4 * L + u) ≤ (edgeSteps L u : ℝ) * (3 * u / 320) := by
      rwa [div_le_iff₀ (by positivity)] at hN
    have hN0 : (0 : ℝ) ≤ edgeSteps L u := by positivity
    have : (edgeSteps L u : ℝ) * (3 * u / 320) ≤ (edgeSteps L u : ℝ) * (s / 5) :=
      mul_le_mul_of_nonneg_left (by rw [hDc] at hs1; linarith) hN0
    linarith
  have h0 : ∫ x in closedBall a₀ (Dc / 5), D x ^ 2 ≤ δ := by
    rw [show Dc / 5 = u / 80 by rw [hDc]; ring]; exact hdata
  have key := abs_le_of_cone_chain hD (isOpen_edgeBox L w lo hi h) hΔ hK hbd hn1
    (Nat.succ_pos _) hDc0 ha hau hseg hlen hcone hδ hδM h0
  rw [hey] at key
  exact key

end MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D
