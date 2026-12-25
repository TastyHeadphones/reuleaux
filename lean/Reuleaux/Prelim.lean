import Reuleaux.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Measure.InterBall

/-!
# Preliminaries: Inclusion–Exclusion, Containment Reduction, Bounds, Translation & Continuity

Proves Items 1 and 11:
* Inclusion–exclusion for mutual transits (`|S ∩ (P ∪ M)| = |S ∩ P| + |S ∩ M| - |S ∩ P ∩ M|`,
  Paper Sect. 1, L60–63).
* Exact areas of closed discs, open discs, and circles (`π r²` and `0`).
* Containment reduction (`dist o₁ o₂ + r₁ ≤ r₂ → D₁ ⊆ D₂`) and disjointness / external-tangency
  elimination (`r₁ + r₂ ≤ dist o₁ o₂ → area (D₁ ∩ D₂) = 0`, Paper Sect. 2.1, L136–143).
* Plausibility bounds `0 ≤ area (overlap3 D) ≤ π * (min r_k)²` and origin-translation invariance
  (Paper Sect. 2.3, L242; `core.py:502–530`).
* Continuity of `overlap3` area in the radii via
  `TauCeti.continuousAt_measureReal_inter_closedBall`,
  justifying the `±ε` degeneracy averaging limit (Paper Sect. 2.5, L274–280).
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology

namespace Reuleaux

private lemma toReal_ofReal_eq_max (r : ℝ) : (ENNReal.ofReal r).toReal = max r 0 := by
  rcases le_total 0 r with hr | hr
  · rw [ENNReal.toReal_ofReal hr, max_eq_left hr]
  · rw [ENNReal.ofReal_of_nonpos hr, ENNReal.toReal_zero, max_eq_right hr]

private lemma area_closedBall_eq (c : ℂ) (r : ℝ) :
    area (Metric.closedBall c r) = Real.pi * (max r 0) ^ 2 := by
  simp only [area, Measure.real, Complex.volume_closedBall]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_ofReal_eq_max,
    ENNReal.coe_toReal, mul_comm]
  rfl

private lemma area_ball_eq (c : ℂ) (r : ℝ) :
    area (Metric.ball c r) = Real.pi * (max r 0) ^ 2 := by
  simp only [area, Measure.real, Complex.volume_ball]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_ofReal_eq_max,
    ENNReal.coe_toReal, mul_comm]
  rfl

private lemma continuous_area_closedBall (c : ℂ) :
    Continuous (fun r : ℝ => area (Metric.closedBall c r)) := by
  have heq : (fun r : ℝ => area (Metric.closedBall c r)) =
      fun r : ℝ => Real.pi * (max r 0) ^ 2 := funext (area_closedBall_eq c)
  rw [heq]
  exact continuous_const.mul ((continuous_id.max continuous_const).pow 2)

private lemma abs_area_inter_closedBall_sub (S : Set ℂ) (c : ℂ) (r r' : ℝ) :
    |area (S ∩ Metric.closedBall c r') - area (S ∩ Metric.closedBall c r)| ≤
      |area (Metric.closedBall c r') - area (Metric.closedBall c r)| := by
  have hgrow {a b : ℝ} (hab : a ≤ b) :
      area (S ∩ Metric.closedBall c a) ≤ area (S ∩ Metric.closedBall c b) ∧
        area (S ∩ Metric.closedBall c b) ≤
          area (S ∩ Metric.closedBall c a) +
            (area (Metric.closedBall c b) - area (Metric.closedBall c a)) := by
    refine ⟨measureReal_mono (inter_subset_inter_right _ (closedBall_subset_closedBall hab))
      (measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne), ?_⟩
    have hsub : S ∩ Metric.closedBall c b ⊆
        (S ∩ Metric.closedBall c a) ∪ (Metric.closedBall c b \ Metric.closedBall c a) :=
      fun z hz => (em (z ∈ Metric.closedBall c a)).elim
        (fun h => .inl ⟨hz.1, h⟩) fun h => .inr ⟨hz.2, h⟩
    calc area (S ∩ Metric.closedBall c b)
        ≤ area ((S ∩ Metric.closedBall c a) ∪
            (Metric.closedBall c b \ Metric.closedBall c a)) :=
          measureReal_mono hsub (measure_ne_top_of_subset
            (union_subset (inter_subset_right.trans (closedBall_subset_closedBall hab))
              sdiff_subset)
            measure_closedBall_lt_top.ne)
      _ ≤ area (S ∩ Metric.closedBall c a) +
            area (Metric.closedBall c b \ Metric.closedBall c a) :=
          measureReal_union_le _ _
      _ = area (S ∩ Metric.closedBall c a) +
            (area (Metric.closedBall c b) - area (Metric.closedBall c a)) := by
          simp only [area]
          rw [measureReal_sdiff (closedBall_subset_closedBall hab)
            measurableSet_closedBall measure_closedBall_lt_top.ne]
  rcases le_total r r' with hrr | hrr
  · obtain ⟨h1, h2⟩ := hgrow hrr
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · obtain ⟨h1, h2⟩ := hgrow hrr
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- Area of a closed Euclidean disc of radius `r > 0` in `ℂ` is `π r²`. -/
theorem area_closed (D : Disk) : area D.closed = D.diskArea := by
  rw [Disk.closed, Disk.diskArea, area_closedBall_eq, max_eq_left D.radius_pos.le]

/-- Area of an open Euclidean disc of radius `r > 0` in `ℂ` is `π r²`. -/
theorem area_openDisk (D : Disk) : area D.openDisk = D.diskArea := by
  rw [Disk.openDisk, Disk.diskArea, area_ball_eq, max_eq_left D.radius_pos.le]

/-- A circle `sphere c r` in `ℂ` has Lebesgue area zero. -/
theorem area_circle (D : Disk) : area D.circle = 0 := by
  have heq : D.circle = D.closed \ D.openDisk := by
    ext z
    simp [Disk.circle, Disk.closed, Disk.openDisk, le_antisymm_iff]
  rw [heq, area, Disk.closed, Disk.openDisk, measureReal_sdiff ball_subset_closedBall
    measurableSet_ball measure_closedBall_lt_top.ne]
  change area D.closed - area D.openDisk = 0
  rw [area_closed, area_openDisk, sub_self]

/-- **Inclusion–exclusion for mutual transits** (Paper Sect. 1, L60–63):
the stellar area blocked by the union of planet `P` and moon `M` equals the sum of the two
pairwise overlaps minus their triple overlap. -/
theorem inclusion_exclusion_shadow {S P M : Set ℂ} (hP : MeasurableSet P) (hM : MeasurableSet M)
    (hS : volume S ≠ ⊤) :
    area (S ∩ (P ∪ M)) = area (S ∩ P) + area (S ∩ M) - area (S ∩ P ∩ M) := by
  have _ := hM
  have h1 := measure_inter_add_sdiff (μ := volume) (S ∩ (P ∪ M)) hP
  have h1a : S ∩ (P ∪ M) ∩ P = S ∩ P := by
    ext z; simp only [mem_inter_iff, mem_union]; tauto
  have h1b : (S ∩ (P ∪ M)) \ P = (S ∩ M) \ P := by
    ext z; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]; tauto
  rw [h1a, h1b] at h1
  have h2 := measure_inter_add_sdiff (μ := volume) (S ∩ M) hP
  have h2a : S ∩ M ∩ P = S ∩ P ∩ M := by
    ext z; simp only [mem_inter_iff]; tauto
  rw [h2a] at h2
  have hfin_sp : volume (S ∩ P) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hS
  have hfin_sm : volume (S ∩ M) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hS
  have hfin_spm : volume (S ∩ P ∩ M) ≠ ⊤ :=
    measure_ne_top_of_subset (inter_subset_left.trans inter_subset_left) hS
  have hfin_diff : volume ((S ∩ M) \ P) ≠ ⊤ :=
    measure_ne_top_of_subset (sdiff_subset.trans inter_subset_left) hS
  have h1r : area (S ∩ P) + area ((S ∩ M) \ P) = area (S ∩ (P ∪ M)) := by
    simpa only [area, Measure.real, ENNReal.toReal_add hfin_sp hfin_diff] using
      congrArg ENNReal.toReal h1
  have h2r : area (S ∩ P ∩ M) + area ((S ∩ M) \ P) = area (S ∩ M) := by
    simpa only [area, Measure.real, ENNReal.toReal_add hfin_spm hfin_diff] using
      congrArg ENNReal.toReal h2
  linarith

/-- **Containment reduction** (Paper Sect. 2.1, L138–139): if `dist o₁ o₂ + r₁ ≤ r₂` then
`D₁ ⊆ D₂`. -/
theorem containment_subset {D₁ D₂ : Disk}
    (h : dist D₁.center D₂.center + D₁.radius ≤ D₂.radius) :
    D₁.closed ⊆ D₂.closed := by
  intro z hz
  simp only [Disk.closed, mem_closedBall] at hz ⊢
  linarith [dist_triangle z D₁.center D₂.center]

/-- Containment reduces a two-disc overlap to the inner disc. -/
theorem containment_overlap2 {D₁ D₂ : Disk}
    (h : dist D₁.center D₂.center + D₁.radius ≤ D₂.radius) :
    overlap2 D₁ D₂ = D₁.closed :=
  inter_eq_self_of_subset_left (containment_subset h)

/-- Containment allows dropping the containing disc `D₁` from a three-disc intersection. -/
theorem containment_drop {D₀ D₁ D₂ : Disk}
    (h : dist D₀.center D₁.center + D₀.radius ≤ D₁.radius) :
    D₀.closed ∩ D₁.closed ∩ D₂.closed = D₀.closed ∩ D₂.closed := by
  rw [show D₀.closed ∩ D₁.closed = overlap2 D₀ D₁ from rfl, containment_overlap2 h]

/-- Strictly separated discs are disjoint. -/
theorem disjoint_overlap2_of_lt {D₁ D₂ : Disk}
    (h : D₁.radius + D₂.radius < dist D₁.center D₂.center) :
    overlap2 D₁ D₂ = ∅ := by
  ext z
  simp only [overlap2, Disk.closed, mem_inter_iff, mem_closedBall, mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2⟩
  linarith [dist_triangle_left D₁.center D₂.center z]

/-- Disjoint or externally tangent discs (`r₁ + r₂ ≤ d`) have overlap of area zero
(Paper Sect. 2.1, L140–141). -/
theorem area_overlap2_eq_zero_of_ge {D₁ D₂ : Disk}
    (h : D₁.radius + D₂.radius ≤ dist D₁.center D₂.center) :
    area (overlap2 D₁ D₂) = 0 := by
  rcases h.lt_or_eq with hlt | heq
  · rw [disjoint_overlap2_of_lt hlt, area, measureReal_empty]
  · set r₁ := D₁.radius
    set r₂ := D₂.radius
    set o₁ := D₁.center
    set o₂ := D₂.center
    set d := dist o₁ o₂
    have hd_pos : 0 < d := by linarith [D₁.radius_pos, D₂.radius_pos]
    set p : ℂ := o₁ + ((r₁ / d : ℝ) : ℂ) * (o₂ - o₁)
    have hsub : overlap2 D₁ D₂ ⊆ {p} := by
      intro z hz
      simp only [overlap2, Disk.closed, mem_inter_iff, mem_closedBall] at hz
      have h1 : ‖z - o₁‖ ≤ r₁ := by simpa [dist_eq_norm] using hz.1
      have h2 : ‖o₂ - z‖ ≤ r₂ := by
        rw [norm_sub_rev]
        simpa [dist_eq_norm] using hz.2
      have hsum : ‖o₂ - o₁‖ = r₁ + r₂ := by
        rw [norm_sub_rev]
        simpa [dist_eq_norm, d] using heq.symm
      have htri : ‖o₂ - o₁‖ ≤ ‖z - o₁‖ + ‖o₂ - z‖ := by
        have : o₂ - o₁ = (z - o₁) + (o₂ - z) := by ring
        rw [this]
        exact norm_add_le _ _
      have hu_norm : ‖z - o₁‖ = r₁ := by linarith
      have hv_norm : ‖o₂ - z‖ = r₂ := by linarith
      set u : ℂ := z - o₁
      set v : ℂ := o₂ - z
      have hnsq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      have hsq_u : u.re ^ 2 + u.im ^ 2 = r₁ ^ 2 := by rw [← hnsq, hu_norm]
      have hsq_v : v.re ^ 2 + v.im ^ 2 = r₂ ^ 2 := by rw [← hnsq, hv_norm]
      have hsq_w : (u.re + v.re) ^ 2 + (u.im + v.im) ^ 2 = (r₁ + r₂) ^ 2 := by
        have hw : o₂ - o₁ = u + v := by simp [u, v]
        have h := hnsq (o₂ - o₁)
        rw [hsum, hw, Complex.add_re, Complex.add_im] at h
        exact h.symm
      have hdot : u.re * v.re + u.im * v.im = r₁ * r₂ := by nlinarith
      have hdiff_sq : (r₂ * u.re - r₁ * v.re) ^ 2 + (r₂ * u.im - r₁ * v.im) ^ 2 = 0 := by
        nlinarith
      have hre : r₂ * u.re = r₁ * v.re := by nlinarith
      have him : r₂ * u.im = r₁ * v.im := by nlinarith
      have hmul_eq : (r₁ + r₂) * u.re = r₁ * (o₂ - o₁).re ∧
          (r₁ + r₂) * u.im = r₁ * (o₂ - o₁).im := by
        have hw : o₂ - o₁ = u + v := by simp [u, v]
        rw [hw, Complex.add_re, Complex.add_im]
        exact ⟨by linarith, by linarith⟩
      rw [mem_singleton_iff]
      apply Complex.ext
      · simp only [p, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        have hu_re : u.re = z.re - o₁.re := rfl
        have : z.re - o₁.re = r₁ / d * (o₂ - o₁).re := by
          rw [div_mul_eq_mul_div, eq_div_iff hd_pos.ne', ← heq, mul_comm]
          exact hmul_eq.1
        linarith
      · simp only [p, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        have hu_im : u.im = z.im - o₁.im := rfl
        have : z.im - o₁.im = r₁ / d * (o₂ - o₁).im := by
          rw [div_mul_eq_mul_div, eq_div_iff hd_pos.ne', ← heq, mul_comm]
          exact hmul_eq.2
        linarith
    have hle : area (overlap2 D₁ D₂) ≤ area ({p} : Set ℂ) :=
      measureReal_mono hsub (by simp [measure_singleton])
    have hsing : area ({p} : Set ℂ) = 0 := by simp [area, Measure.real, measure_singleton]
    exact le_antisymm (hle.trans_eq hsing) measureReal_nonneg

/-- If any pair of the three discs is disjoint or externally tangent, the triple overlap has
area zero. -/
theorem area_overlap3_eq_zero_of_ge (D : Fin 3 → Disk) {i j : Fin 3} (hij : i ≠ j)
    (h : (D i).radius + (D j).radius ≤ dist (D i).center (D j).center) :
    area (overlap3 D) = 0 := by
  have hsub : overlap3 D ⊆ overlap2 (D i) (D j) := by
    intro z hz
    simp only [overlap3, overlap2, mem_inter_iff] at hz ⊢
    fin_cases i <;> fin_cases j <;> simp_all
  have hfin : volume (overlap2 (D i) (D j)) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne
  exact le_antisymm
    ((measureReal_mono hsub hfin).trans_eq (area_overlap2_eq_zero_of_ge h))
    measureReal_nonneg

/-- Non-negativity of the triple-overlap area. -/
theorem area_overlap3_nonneg (D : Fin 3 → Disk) : 0 ≤ area (overlap3 D) :=
  measureReal_nonneg

/-- Plausibility upper bound: the triple-overlap area never exceeds the area of the smallest disc
(`core.py:502`). -/
theorem area_overlap3_le_min_disk (D : Fin 3 → Disk) :
    area (overlap3 D) ≤ Real.pi * (min (D 0).radius (min (D 1).radius (D 2).radius)) ^ 2 := by
  have hle (i : Fin 3) : area (overlap3 D) ≤ Real.pi * (D i).radius ^ 2 := by
    have hsub : overlap3 D ⊆ (D i).closed := by
      intro z hz
      simp only [overlap3, mem_inter_iff] at hz
      fin_cases i <;> simp_all
    calc area (overlap3 D) ≤ area (D i).closed :=
          measureReal_mono hsub measure_closedBall_lt_top.ne
      _ = Real.pi * (D i).radius ^ 2 := area_closed (D i)
  rcases min_choice (D 0).radius (min (D 1).radius (D 2).radius) with h0 | h12
  · rw [h0]; exact hle 0
  · rw [h12]
    rcases min_choice (D 1).radius (D 2).radius with h1 | h2
    · rw [h1]; exact hle 1
    · rw [h2]; exact hle 2

/-- **Translation invariance** (Paper Sect. 2.3, L242; `core.py:509`): shifting all three centres
by the same vector preserves the overlap area. -/
theorem area_overlap3_translate (D : Fin 3 → Disk) (t : ℂ) :
    area (overlap3 (fun i => (D i).translate t)) = area (overlap3 D) := by
  have heq : overlap3 (fun i => (D i).translate t) = (· + (-t)) ⁻¹' overlap3 D := by
    ext z
    simp only [overlap3, Disk.closed, Disk.translate, mem_inter_iff, mem_preimage, mem_closedBall,
      dist_eq_norm]
    simp [sub_eq_add_neg, add_assoc]
  rw [area, Measure.real, heq, measure_preimage_add_right]
  rfl

/-- Continuity of `r ↦ area (S ∩ closedBall c r)` at every radius `r₀`, via
`TauCeti.continuousAt_measureReal_inter_closedBall`. -/
theorem continuousAt_area_inter_closedBall (S : Set ℂ) (c : ℂ) (r₀ : ℝ) :
    ContinuousAt (fun r : ℝ => area (S ∩ Metric.closedBall c r)) r₀ :=
  TauCeti.continuousAt_measureReal_inter_closedBall volume S (x := c) (r₀ := r₀)
    (continuous_area_closedBall c).continuousAt

/-- **Continuity in radii** (justifying Paper Sect. 2.5): for fixed centres `o`, the triple
overlap area is a continuous function of the three radii `(r₀, r₁, r₂)`. -/
theorem continuous_area_overlap3_radii (o : Fin 3 → ℂ) :
    Continuous (fun r : Fin 3 → ℝ =>
      area (Metric.closedBall (o 0) (r 0) ∩ Metric.closedBall (o 1) (r 1) ∩
        Metric.closedBall (o 2) (r 2))) := by
  rw [continuous_iff_continuousAt]
  intro r
  set F : (Fin 3 → ℝ) → ℝ := fun s =>
    area (Metric.closedBall (o 0) (s 0) ∩ Metric.closedBall (o 1) (s 1) ∩
      Metric.closedBall (o 2) (s 2))
  set B : (Fin 3 → ℝ) → ℝ := fun s =>
    ∑ i : Fin 3, |area (Metric.closedBall (o i) (s i)) - area (Metric.closedBall (o i) (r i))|
  have hbound (s : Fin 3 → ℝ) : dist (F s) (F r) ≤ B s := by
    rw [Real.dist_eq]
    set S0 := Metric.closedBall (o 0) (s 0)
    set S1 := Metric.closedBall (o 1) (s 1)
    set S2 := Metric.closedBall (o 2) (s 2)
    set R0 := Metric.closedBall (o 0) (r 0)
    set R1 := Metric.closedBall (o 1) (r 1)
    set R2 := Metric.closedBall (o 2) (r 2)
    have h2 : |area (S0 ∩ S1 ∩ S2) - area (S0 ∩ S1 ∩ R2)| ≤ |area S2 - area R2| :=
      abs_area_inter_closedBall_sub (S0 ∩ S1) (o 2) (r 2) (s 2)
    have h1 : |area (S0 ∩ S1 ∩ R2) - area (S0 ∩ R1 ∩ R2)| ≤ |area S1 - area R1| := by
      have eq1 : S0 ∩ S1 ∩ R2 = (S0 ∩ R2) ∩ S1 := by ext z; simp only [mem_inter_iff]; tauto
      have eq2 : S0 ∩ R1 ∩ R2 = (S0 ∩ R2) ∩ R1 := by ext z; simp only [mem_inter_iff]; tauto
      rw [eq1, eq2]
      exact abs_area_inter_closedBall_sub (S0 ∩ R2) (o 1) (r 1) (s 1)
    have h0 : |area (S0 ∩ R1 ∩ R2) - area (R0 ∩ R1 ∩ R2)| ≤ |area S0 - area R0| := by
      have eq1 : S0 ∩ R1 ∩ R2 = (R1 ∩ R2) ∩ S0 := by ext z; simp only [mem_inter_iff]; tauto
      have eq2 : R0 ∩ R1 ∩ R2 = (R1 ∩ R2) ∩ R0 := by ext z; simp only [mem_inter_iff]; tauto
      rw [eq1, eq2]
      exact abs_area_inter_closedBall_sub (R1 ∩ R2) (o 0) (r 0) (s 0)
    have hsum : B s = |area S0 - area R0| + |area S1 - area R1| + |area S2 - area R2| := by
      simp [B, Fin.sum_univ_three, S0, S1, S2, R0, R1, R2]
    rw [hsum]
    have htri : |area (S0 ∩ S1 ∩ S2) - area (R0 ∩ R1 ∩ R2)| ≤
        |area (S0 ∩ S1 ∩ S2) - area (S0 ∩ S1 ∩ R2)| +
        |area (S0 ∩ S1 ∩ R2) - area (S0 ∩ R1 ∩ R2)| +
        |area (S0 ∩ R1 ∩ R2) - area (R0 ∩ R1 ∩ R2)| := by
      calc |area (S0 ∩ S1 ∩ S2) - area (R0 ∩ R1 ∩ R2)|
          = |(area (S0 ∩ S1 ∩ S2) - area (S0 ∩ S1 ∩ R2)) +
              (area (S0 ∩ S1 ∩ R2) - area (S0 ∩ R1 ∩ R2)) +
              (area (S0 ∩ R1 ∩ R2) - area (R0 ∩ R1 ∩ R2))| := by ring_nf
        _ ≤ |(area (S0 ∩ S1 ∩ S2) - area (S0 ∩ S1 ∩ R2)) +
              (area (S0 ∩ S1 ∩ R2) - area (S0 ∩ R1 ∩ R2))| +
              |area (S0 ∩ R1 ∩ R2) - area (R0 ∩ R1 ∩ R2)| := abs_add_le _ _
        _ ≤ |area (S0 ∩ S1 ∩ S2) - area (S0 ∩ S1 ∩ R2)| +
              |area (S0 ∩ S1 ∩ R2) - area (S0 ∩ R1 ∩ R2)| +
              |area (S0 ∩ R1 ∩ R2) - area (R0 ∩ R1 ∩ R2)| := by
            gcongr; exact abs_add_le _ _
    linarith
  have hB_cont : Continuous B := by
    have heq : B = fun s =>
        |area (Metric.closedBall (o 0) (s 0)) - area (Metric.closedBall (o 0) (r 0))| +
        |area (Metric.closedBall (o 1) (s 1)) - area (Metric.closedBall (o 1) (r 1))| +
        |area (Metric.closedBall (o 2) (s 2)) - area (Metric.closedBall (o 2) (r 2))| := by
      ext s; simp [B, Fin.sum_univ_three]
    rw [heq]
    have hc (i : Fin 3) : Continuous (fun s : Fin 3 → ℝ =>
        |area (Metric.closedBall (o i) (s i)) - area (Metric.closedBall (o i) (r i))|) :=
      (((continuous_area_closedBall (o i)).comp (continuous_apply i)).sub continuous_const).abs
    exact ((hc 0).add (hc 1)).add (hc 2)
  have hB_tendsto : Tendsto B (𝓝 r) (𝓝 0) := by
    have h0 : B r = 0 := by simp [B]
    simpa [h0] using (hB_cont.continuousAt (x := r)).tendsto
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) hbound hB_tendsto)

/-- **Degeneracy-perturbation limit** (Paper Sect. 2.5, L274–280; `core.py:718–728`):
for any centres `o`, radii `r`, and perturbation direction `f`, the symmetric average of areas
with radii nudged by `±ε f` converges to the exact unperturbed area as `ε → 0`. -/
theorem tendsto_avg_perturbed_area (o : Fin 3 → ℂ) (r f : Fin 3 → ℝ) :
    Tendsto (fun ε : ℝ =>
      (area (Metric.closedBall (o 0) (r 0 + ε * f 0) ∩
              Metric.closedBall (o 1) (r 1 + ε * f 1) ∩
              Metric.closedBall (o 2) (r 2 + ε * f 2)) +
       area (Metric.closedBall (o 0) (r 0 - ε * f 0) ∩
              Metric.closedBall (o 1) (r 1 - ε * f 1) ∩
              Metric.closedBall (o 2) (r 2 - ε * f 2))) / 2)
      (𝓝 0)
      (𝓝 (area (Metric.closedBall (o 0) (r 0) ∩
                  Metric.closedBall (o 1) (r 1) ∩
                  Metric.closedBall (o 2) (r 2)))) := by
  have hF := continuous_area_overlap3_radii o
  have hg1 : Continuous (fun ε : ℝ => fun i : Fin 3 => r i + ε * f i) :=
    continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)
  have hg2 : Continuous (fun ε : ℝ => fun i : Fin 3 => r i - ε * f i) :=
    continuous_pi fun i => continuous_const.sub (continuous_id.mul continuous_const)
  have hcomb := (((hF.comp hg1).add (hF.comp hg2)).div_const 2).continuousAt (x := 0)
  simpa [Function.comp_def] using hcomb.tendsto

end Reuleaux
