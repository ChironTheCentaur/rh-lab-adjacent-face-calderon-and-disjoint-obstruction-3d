# Adjacent-Face 3D Calderón Uniqueness (Affine Layer) & Disjoint-Patch Harmonic-Gauge Obstruction (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization establishing BOTH **sharp adjacent-face partial-data 3D Calderón uniqueness** AND its **matching Daudé–Kamran–Nicoleau (2019, *Ann. Inst. Fourier* 69, `doi:10.5802/aif.3242`) disjoint-patch non-uniqueness obstruction**:

1. **`adjacent_face_calderon_unique_3d`** & **`adjacent_face_calderon_unique_nonvacuous_3d`** — Exact doubly-local weak `H¹(Q_L)` DtN data on open patches containing adjacent-face half-discs touching a cube edge uniquely determine conductivities in `AffineAprioriClass` (unknown affine boundary layer, arbitrary interior core), with a non-constant witness on disjoint open patches.
2. **`pairing_eq_of_harmonic_gauge_3d`** — Harmonic-gauge invariance (`γ = c²`, `Δc = 0`, `c = 1` on `∂Q_L ∩ (V_D ∪ V_N)`) yields identical doubly-local weak `H¹(Q_L)` DtN pairings for disjoint patches.
3. **`disjoint_patch_not_unique_any_placement_3d`** — Explicit smooth witness `√γ = 1 + (x₀ - L/2)(x₁ - L/2)/(4L²)` (`γ(0) ≠ 1`) breaking `AffineLayer` for every `σ ≤ L/2` and proving disjoint-patch Calderón uniqueness fails on the same face, on adjacent faces, and (even inside `AffineLayerClass`) on opposite faces.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
