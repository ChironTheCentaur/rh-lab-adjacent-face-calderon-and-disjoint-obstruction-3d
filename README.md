# Adjacent-Face 3D Calderón Uniqueness (Patches Anywhere), Quantitative Log Stability & Disjoint-Patch Obstruction (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization establishing the complete sharp boundary for partial-data 3D Calderón inverse problems on the cube `Q_L = [-L/2, L/2]³`:

1. **`adjacent_face_calderon_unique_anywhere_3d`** & **`_nonvacuous_3d`** — **Theorem B (Patches Anywhere):** exact doubly-local weak `H¹(Q_L)` DtN data on arbitrary open patches anywhere inside two adjacent open faces (NOT required to touch the common edge!) uniquely determine conductivities in `AffineAprioriClass` (unknown affine boundary layer, arbitrary interior core), witnessed by disjoint radius-`L/4` centre patches staying distance `L/4` from the edge.
2. **`adjacent_face_calderon_log_stability_3d`** & **`_nonvacuous_3d`** — Quantitative logarithmic stability `|γ₁ x - γ₂ x| ≤ K (log (1/ε))^{-(2/5)·2α/(2α+3)}` from noisy adjacent-face partial DtN data.
3. **`pairing_eq_of_harmonic_gauge_3d`** & **`disjoint_patch_not_unique_any_placement_3d`** — Matching Daudé–Kamran–Nicoleau (2019, *Ann. Inst. Fourier* 69, `doi:10.5802/aif.3242`) harmonic-gauge obstruction showing uniqueness fails without the affine layer on same and adjacent faces, and fails even inside `AffineLayerClass` on opposite faces.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
