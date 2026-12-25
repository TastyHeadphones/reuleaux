import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Set.Card

/-!
# Core Definitions for the Three-Circle Overlap Formalisation

Canonical complex-plane (`ℂ ≃ ℝ²`) definitions for the paper
*"An exact and fast solution for the common overlap of three discs in mutual transits and
eclipses"* (Hippke & Heller, A&A) and the companion Python package `reuleaux`.

Using `ℂ` as the ambient Euclidean plane aligns directly with both Mathlib's measure/metric
theory (`Metric.closedBall`, `MeasureTheory.volume`) and TauCeti's Jordan curve theorem
(`TauCeti.IsJordanCurve`, `TauCeti.filledHull`) and Green's theorem
(`TauCeti.Green.green_ac_jordan`, `TauCeti.signedArea`).
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace Reuleaux

/-- A closed Euclidean disc in the plane `ℂ` with strictly positive radius. -/
structure Disk where
  center : ℂ
  radius : ℝ
  radius_pos : 0 < radius

namespace Disk

/-- The closed disc `{z : ℂ | dist z o ≤ r}`. -/
def closed (D : Disk) : Set ℂ := Metric.closedBall D.center D.radius

/-- The open disc `{z : ℂ | dist z o < r}`. -/
def openDisk (D : Disk) : Set ℂ := Metric.ball D.center D.radius

/-- The bounding circle `{z : ℂ | dist z o = r}`. -/
def circle (D : Disk) : Set ℂ := Metric.sphere D.center D.radius

/-- The Lebesgue area `π r²` of the disc. -/
def diskArea (D : Disk) : ℝ := Real.pi * D.radius ^ 2

/-- Translate a disc by a displacement `t : ℂ`. -/
def translate (D : Disk) (t : ℂ) : Disk where
  center := D.center + t
  radius := D.radius
  radius_pos := D.radius_pos

end Disk

/-- The real-valued Lebesgue area of a planar region `S ⊆ ℂ`. -/
def area (S : Set ℂ) : ℝ := MeasureTheory.volume.real S

/-- The common overlap of two closed discs `D₁ ∩ D₂`. -/
def overlap2 (D₁ D₂ : Disk) : Set ℂ := D₁.closed ∩ D₂.closed

/-- The common overlap of three closed discs `D₀ ∩ D₁ ∩ D₂`. -/
def overlap3 (D : Fin 3 → Disk) : Set ℂ := (D 0).closed ∩ (D 1).closed ∩ (D 2).closed

/-- Two-dimensional cross product `u × v = u_x v_y - u_y v_x`. -/
def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- Two-dimensional dot product `u · v = u_x v_x + u_y v_y`. -/
def dot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

/-- Exact mathematical `atan2(y, x) ∈ (-π, π]`, realised via `Complex.arg ⟨x, y⟩`. -/
def atan2 (y x : ℝ) : ℝ := Complex.arg ⟨x, y⟩

/-- Counter-clockwise central angle from local vector `u` to `v` in `(0, 2π]`
(Paper Eq. (3) and `core.py:_arc_angle`). -/
def arcAngle (u v : ℂ) : ℝ :=
  let t := atan2 (cross u v) (dot u v)
  if t ≤ 0 then t + 2 * Real.pi else t

/-- Area of a circular segment of radius `r` and central angle `Δθ`:
`r² / 2 * (Δθ - sin Δθ)`. -/
def segArea (r Δθ : ℝ) : ℝ := r ^ 2 / 2 * (Δθ - Real.sin Δθ)

/-- Green's-theorem line integral contribution of a single circular arc on `D` from `u` to `v`
with central angle `Δθ` (Paper Eq. (2)). -/
def arcGreenTerm (D : Disk) (u v : ℂ) (Δθ : ℝ) : ℝ :=
  (D.radius ^ 2 * Δθ + D.center.re * (v.im - u.im) - D.center.im * (v.re - u.re)) / 2

/-- Every pair of circles in a 3-disc configuration crosses transversally at two distinct points
(the state after containment reduction and disjointness elimination in Sect. 2.1). -/
def PairwiseCrossing (D : Fin 3 → Disk) : Prop :=
  ∀ i j : Fin 3, i ≠ j →
    |(D i).radius - (D j).radius| < dist (D i).center (D j).center ∧
      dist (D i).center (D j).center < (D i).radius + (D j).radius

/-- General-position condition of the Proposition (Sect. 2.1): no crossing of two circles lies
on the third circle. -/
def NoTriplePoint (D : Fin 3 → Disk) : Prop :=
  ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ p : ℂ, p ∈ (D i).circle → p ∈ (D j).circle → p ∉ (D k).circle

/-- A reduced non-degenerate 3-disc configuration: pairwise crossing with no triple points. -/
def ReducedConfig (D : Fin 3 → Disk) : Prop :=
  PairwiseCrossing D ∧ NoTriplePoint D

/-- Vertices contributed by the pair `(i, j)`: crossings of `C_i` and `C_j`
strictly inside `D_k`. -/
def pairVertices (D : Fin 3 → Disk) (i j k : Fin 3) : Set ℂ :=
  (D i).circle ∩ (D j).circle ∩ (D k).openDisk

/-- The full vertex set `𝒱` of `R = D₀ ∩ D₁ ∩ D₂` (Sect. 2.1). -/
def vertexSet (D : Fin 3 → Disk) : Set ℂ :=
  pairVertices D 0 1 2 ∪ pairVertices D 0 2 1 ∪ pairVertices D 1 2 0

/-- The vertex count `V = |𝒱|` (Sect. 2.1). -/
def vertexCount (D : Fin 3 → Disk) : ℕ := (vertexSet D).ncard

/-- Point at angle `t` on circle `D`: `o + r e^{i t}`. -/
def circlePt (D : Disk) (t : ℝ) : ℂ :=
  D.center + (D.radius : ℂ) * Complex.exp (Complex.I * (t : ℂ))

/-- A counter-clockwise circular boundary arc on circle `D idx`, from `startPt` to `endPt`,
sweeping central angle `angle ∈ (0, 2π]`. -/
structure BoundaryArc (D : Fin 3 → Disk) where
  idx : Fin 3
  startPt : ℂ
  endPt : ℂ
  angle : ℝ
  start_on : startPt ∈ (D idx).circle
  end_on : endPt ∈ (D idx).circle
  angle_pos : 0 < angle
  angle_le : angle ≤ 2 * Real.pi
  end_eq : endPt = (D idx).center +
    (startPt - (D idx).center) * Complex.exp (Complex.I * (angle : ℂ))

/-- Point at fraction `s ∈ [0, 1]` along a boundary arc `A`, parametrised CCW at constant
angular speed. -/
def BoundaryArc.eval {D : Fin 3 → Disk} (A : BoundaryArc D) (s : ℝ) : ℂ :=
  (D A.idx).center +
    (A.startPt - (D A.idx).center) * Complex.exp (Complex.I * ((s * A.angle : ℝ) : ℂ))

/-- A closed cycle of `n ≥ 1` circular boundary arcs with matching consecutive endpoints. -/
structure BoundaryCycle (D : Fin 3 → Disk) (n : ℕ) where
  hn : 0 < n
  arcs : Fin n → BoundaryArc D
  closed : ∀ i : Fin n, (arcs i).endPt = (arcs ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩).startPt

/-- Sum of Paper Eq. (2) arc Green terms around a boundary cycle. -/
def BoundaryCycle.greenSum {D : Fin 3 → Disk} {n : ℕ} (C : BoundaryCycle D n) : ℝ :=
  ∑ i : Fin n, arcGreenTerm (D (C.arcs i).idx) (C.arcs i).startPt (C.arcs i).endPt (C.arcs i).angle

/-- Paper Eq. (4) area formula: circular segments plus basepoint-shifted shoelace polygon. -/
def BoundaryCycle.segPolySum {D : Fin 3 → Disk} {n : ℕ} (C : BoundaryCycle D n) (p : ℂ) : ℝ :=
  (∑ i : Fin n, segArea (D (C.arcs i).idx).radius (C.arcs i).angle) +
    (∑ i : Fin n, cross ((C.arcs i).startPt - p) ((C.arcs i).endPt - p)) / 2

/-- Piecewise circular-arc parametrisation of a boundary cycle on `[0, n]`. -/
def BoundaryCycle.param {D : Fin 3 → Disk} {n : ℕ} (C : BoundaryCycle D n) (t : ℝ) : ℂ :=
  if h : 0 ≤ t ∧ t < n then
    let k := Nat.floor t
    have hk : k < n := (Nat.floor_lt h.1).mpr h.2
    (C.arcs ⟨k, hk⟩).eval (t - (k : ℝ))
  else
    (C.arcs ⟨0, C.hn⟩).startPt

/-- Open CCW arc on circle `D` from `u` to `v` (strictly between angle `0` and `arcAngle`). -/
def openCCWArc (D : Disk) (u v : ℂ) : Set ℂ :=
  {z : ℂ | ∃ θ : ℝ, 0 < θ ∧ θ < arcAngle (u - D.center) (v - D.center) ∧
    z = D.center + (u - D.center) * Complex.exp (Complex.I * (θ : ℂ))}

/-- Closed CCW arc on circle `D` from `u` to `v`. -/
def closedCCWArc (D : Disk) (u v : ℂ) : Set ℂ :=
  {z : ℂ | ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ arcAngle (u - D.center) (v - D.center) ∧
    z = D.center + (u - D.center) * Complex.exp (Complex.I * (θ : ℂ))}

/-- Midpoint of the CCW arc from `u` to `v` on circle `D` (Sect. 2.2, `core.py:428–439`). -/
def arcMidpoint (D : Disk) (u v : ℂ) : ℂ :=
  let u' := u - D.center
  let v' := v - D.center
  let w := u' + v'
  if w = 0 then
    D.center + Complex.I * u'
  else
    let sgn : ℝ := if 0 < cross u' v' then 1 else -1
    D.center + ((sgn * D.radius / ‖w‖ : ℝ) : ℂ) * w

/-- The 9-term Taylor polynomial of `θ - sin θ` (Sect. 2.3). -/
def sinDiffTaylor9 (θ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 9, (-1 : ℝ) ^ (n + 1) * θ ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ)

/-- Exact Horner evaluation of `_seg` for `θ < 0.5` in `core.py:130–135`. -/
def segHorner (r δ : ℝ) : ℝ :=
  let x := δ * δ
  let p :=
    (1 / 6 - x * (1 / 120 - x * (1 / 5040 - x * (1 / 362880
    - x * (1 / 39916800 - x * (1 / 6227020800 - x * (1 / 1307674368000
    - x * (1 / 355687428096000 - x / 121645100408832000))))))))
  (1 / 2) * r * r * δ * x * p

/-- Kahan's bracketed Heron product for sides `(α, β, γ)` (Paper Eq. (5)). -/
def kahanHeronProd (α β γ : ℝ) : ℝ :=
  (α + (β + γ)) * (γ - (α - β)) * (γ + (α - β)) * (α + (β - γ))

/-- Textbook Heron product `Π` from Paper Eq. (1). -/
def heronProd (r₁ r₂ d : ℝ) : ℝ :=
  (-d + r₁ + r₂) * (d + r₁ - r₂) * (d - r₁ + r₂) * (d + r₁ + r₂)

/-- Exact segment centroid offset `e(φ)/r` beyond chord midpoint (Paper Eq. (6)). -/
def centroidOffsetUnit (φ : ℝ) : ℝ :=
  4 * Real.sin φ ^ 3 / (3 * (2 * φ - Real.sin (2 * φ))) - Real.cos φ

/-- Exact rational 10-term Taylor polynomial of `e(φ)/r` up to `φ²⁰`
(Paper Eq. (6) and `core.py:_E_SERIES`). -/
def centroidOffsetSeries20 (φ : ℝ) : ℝ :=
  let x := φ ^ 2
  (1 / 5 : ℝ) * x
  - (13 / 1050 : ℝ) * x ^ 2
  + (29 / 63000 : ℝ) * x ^ 3
  - (719 / 48510000 : ℝ) * x ^ 4
  - (120019 / 227026800000 : ℝ) * x ^ 5
  - (1627693 / 47675628000000 : ℝ) * x ^ 6
  - (930943 / 1246901040000000 : ℝ) * x ^ 7
  + (42489011893 / 711444326392800000000 : ℝ) * x ^ 8
  + (4420215962797 / 512239915002816000000000 : ℝ) * x ^ 9
  + (6294453727199447 / 10721181421008938880000000000 : ℝ) * x ^ 10

end Reuleaux
