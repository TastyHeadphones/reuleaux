# Formal Verification in Lean 4

This directory contains a complete Lean 4 formalisation (against Mathlib `v4.37.0-rc1` and [TauCeti](https://github.com/TauCetiProject/TauCeti)) of the mathematical propositions, geometric identities, area/centroid formulas, and Taylor remainder bounds in:

- Hippke & Heller (2026), *"An exact and fast solution for the common overlap of three discs in mutual transits and eclipses"* ([arXiv:2611.31456](https://arxiv.org/abs/2611.31456), accepted in A&A), and
- the exact real-number formulas implemented in [`src/reuleaux/core.py`](../src/reuleaux/core.py).

Out of scope (empirical / hardware-dependent): IEEE 754 floating-point backward-stability experiments (`2.01 κu`, Table 1), third-party software benchmarks (`gefera`, `eulerr`, `venn.js`, `matplotlib-venn`, Shapely, Table 2), CPU timings (Table 3), and specific floating-point tolerance constants (`1e-12`, `1e-9`). All exact identities underlying numerical stability—including Kahan's Heron bracketing, the 9-term Taylor remainder of `θ - sin θ`, the order-`φ²⁰` centroid series remainder, and continuity of the overlap area in the radii—are formally proved over `ℝ` / `ℂ`.

## Verification summary

- **12 Lean modules**, **8,681 lines**
- **246 declarations (137 theorems)** audited via `Lean.collectAxioms` ([`scripts/audit_axioms.lean`](scripts/audit_axioms.lean))
- **0 `sorry`s, 0 custom axioms, 0 `native_decide`** — every theorem depends solely on Lean's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Module layout

| File | Verified Content | Paper / Code Reference |
|---|---|---|
| [`Reuleaux/Defs.lean`](Reuleaux/Defs.lean) | Canonical planar (`ℂ`) definitions of discs, circles, overlaps, crossings, vertices, CCW arcs, boundary cycles, `arcAngle`, `segArea`, `kahanHeronProd`, `sinDiffTaylor9`, `segHorner`, and `centroidOffsetSeries20` | Sects. 2.1–2.6, `core.py` |
| [`Reuleaux/Prelim.lean`](Reuleaux/Prelim.lean) | Inclusion–exclusion for mutual transits, disc/circle areas, containment & disjointness reductions, plausibility bounds, translation invariance, and continuity of overlap area in radii (justifying `±ε` degeneracy averaging via `TauCeti.continuousAt_measureReal_inter_closedBall`) | Sects. 1, 2.1, 2.3, 2.5 |
| [`Reuleaux/Crossings.lean`](Reuleaux/Crossings.lean) | Radical-line distances `a₁ + a₂ = d`, crossing formula `4d²h² = 16Δ² = Π`, exact equivalence with Kahan's sorted/bracketed Heron product (Eq. 5), and exact two-point characterisation of `C₁ ∩ C₂` | Sect. 2.4, Eq. (5), `core.py:_half_chord2` |
| [`Reuleaux/Lens.lean`](Reuleaux/Lens.lean) | Exact two-disc lens area via stable `2 atan2(h, aᵢ)` segments and equivalence with textbook `arccos` Eq. (1); minor & Gordon–Agol (2022) major/reflex chord identities; proof that Fewell (2006) Eq. (16) / Kipping (2011) Eq. (37) is continuous at `Δθ = π` and underestimates reflex segments by `r²(Δθ - π)` | Sects. 1, 2.4, 3.2, Eq. (1) |
| [`Reuleaux/Taylor.lean`](Reuleaux/Taylor.lean) | Alternating-series remainder bounds for `sin θ`, exact Horner equivalence of `_seg` (`core.py:130–135`) with the 9-term Taylor polynomial `sinDiffTaylor9`, exact bound `0 ≤ T₉(θ) - (θ - sin θ) ≤ θ²¹ / 21!`, and explicit absolute (`< 10⁻²⁶`) and relative (`< 10⁻²⁴ ≪ 2⁻⁵³`) error bounds for `0 < θ < 0.5` | Sect. 2.3, `core.py:_seg` |
| [`Reuleaux/ArcGeometry.lean`](Reuleaux/ArcGeometry.lean) | Uniform `atan2` central angle `Δθ ∈ (0, 2π]` (Eq. 3), `u' × v' = r² sin Δθ`, cross-product span tests (minor, reflex, antipodal), arc midpoint formula, and exact Green arc line integral (Eq. 2) | Sects. 2.2–2.3, Eqs. (2)–(3) |
| [`Reuleaux/Topology.lean`](Reuleaux/Topology.lean) | **Main Proposition**: convexity + Jordan curve theorem (`TauCeti.isJordanCurve_frontier_of_convex`, `Convex.filledHull_frontier`, `filledHull_sphere`), covering lemma (`Cᵢ ⊆ Dⱼ ∪ Dₖ ⇒ Dᵢ ⊆ Dⱼ ∪ Dₖ`), arc-endpoint parity `2 aᵢ = vᵢⱼ + vᵢₖ`, `V ∈ {0, 2, 3, 4}`, and full five-topology classification (empty, disc, lens, circular triangle, circular quadrilateral) | Sect. 2.1, Proposition |
| [`Reuleaux/Walk.lean`](Reuleaux/Walk.lean) | Constant membership along crossing-free arcs, uniqueness of the CCW outgoing boundary arc from every vertex, construction of the single simple closed CCW `V`-cycle tracing `frontier (overlap3 D)` with `AbsolutelyContinuousOnInterval`, and specialised `V = 3` and `V = 4` fast-path characterisations | Sect. 2.2, `core.py:378–499` |
| [`Reuleaux/GreenArea.lean`](Reuleaux/GreenArea.lean) | Algebraic regrouping from Eq. (2) to Eq. (4) (segments + basepoint-shifted shoelace polygon), positive orientation via `TauCeti.Contour.jordanSign_eq_one_iff_eventually_mem_filledHull_sdiff`, and the unconditional **Green's-theorem area identity** (`TauCeti.AbsolutelyContinuousOnInterval.signedArea_eq_jordanSign_mul_volume_real`) for all five topologies and arbitrary arc lengths (including reflex arcs `Δθ > π`) | Sect. 2.3, Eqs. (2)–(4) |
| [`Reuleaux/Centroid.lean`](Reuleaux/Centroid.lean) | Exact 2D moment integrals of a circular segment yielding Paper Eq. (6), exact rational 10-term Taylor expansion up to `φ²⁰` (`core.py:_E_SERIES`) with rigorous error bound `< 10⁻¹⁸` for `0 < φ < 0.5`, leading two-term bound (`φ²/5 - 13φ⁴/1050`), full-disc centroid, and composite polygon-plus-segment first-moment decomposition | Sect. 2.6, Eq. (6), `core.py:566–664` |
| [`Reuleaux/ChordIntegral.lean`](Reuleaux/ChordIntegral.lean) | Independent Fubini vertical chord-length integral formula (`reference_area`) | Sect. 3.1, `core.py:reference_area` |

## Reproducing the verification

```bash
cd lean
lake build
lake env lean scripts/audit_axioms.lean
```
