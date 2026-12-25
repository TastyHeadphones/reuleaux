import Reuleaux.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Independent Vertical Chord-Length Integral Formula

Proves Item 12 (Paper Sect. 3.1, L312; `core.py:reference_area`, L782–790):
for any three discs `D₀, D₁, D₂`, Fubini's theorem expresses the common overlap area directly as
the 1D integral of the vertical chord length

  `A = ∫_{x_lo}^{x_hi} max(0, min_k (y_k + s_k(x)) - max_k (y_k - s_k(x))) dx`

where `s_k(x) = √(r_k² - (x - x_k)²)`, `x_lo = max_k (x_k - r_k)`, and `x_hi = min_k (x_k + r_k)`.
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace Reuleaux

/-- Vertical half-chord `s_k(x) = √(r_k² - (x - x_k)²)` of disc `D` at abscissa `x`. -/
def halfChordAt (D : Disk) (x : ℝ) : ℝ :=
  Real.sqrt (D.radius ^ 2 - (x - D.center.re) ^ 2)

/-- Vertical chord length of `overlap3 D` at abscissa `x` (Paper Sect. 3.1, L312):
`max(0, min_k (y_k + s_k(x)) - max_k (y_k - s_k(x)))`. -/
def chordHeight3 (D : Fin 3 → Disk) (x : ℝ) : ℝ :=
  let hi := min ((D 0).center.im + halfChordAt (D 0) x)
    (min ((D 1).center.im + halfChordAt (D 1) x) ((D 2).center.im + halfChordAt (D 2) x))
  let lo := max ((D 0).center.im - halfChordAt (D 0) x)
    (max ((D 1).center.im - halfChordAt (D 1) x) ((D 2).center.im - halfChordAt (D 2) x))
  max 0 (hi - lo)

/-- Left x-extent `max_k (x_k - r_k)` of `overlap3 D`. -/
def xExtentLo (D : Fin 3 → Disk) : ℝ :=
  max ((D 0).center.re - (D 0).radius)
    (max ((D 1).center.re - (D 1).radius) ((D 2).center.re - (D 2).radius))

/-- Right x-extent `min_k (x_k + r_k)` of `overlap3 D`. -/
def xExtentHi (D : Fin 3 → Disk) : ℝ :=
  min ((D 0).center.re + (D 0).radius)
    (min ((D 1).center.re + (D 1).radius) ((D 2).center.re + (D 2).radius))

private lemma mem_disk_closed_iff (D : Disk) (x y : ℝ) :
    (⟨x, y⟩ : ℂ) ∈ D.closed ↔
      (x - D.center.re) ^ 2 + (y - D.center.im) ^ 2 ≤ D.radius ^ 2 := by
  rw [Disk.closed, Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖(⟨x, y⟩ : ℂ) - D.center‖ ^ 2 =
      (x - D.center.re) ^ 2 + (y - D.center.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  rw [← hsq]
  constructor
  · intro h; nlinarith [norm_nonneg ((⟨x, y⟩ : ℂ) - D.center), D.radius_pos]
  · intro h; nlinarith [norm_nonneg ((⟨x, y⟩ : ℂ) - D.center), D.radius_pos]

/-- Vertical slice of a single closed disc at `x` inside `[x_k - r_k, x_k + r_k]`. -/
lemma disk_vertical_slice (D : Disk) {x : ℝ}
    (hx : x ∈ Icc (D.center.re - D.radius) (D.center.re + D.radius)) :
    {y : ℝ | (⟨x, y⟩ : ℂ) ∈ D.closed} =
      Icc (D.center.im - halfChordAt D x) (D.center.im + halfChordAt D x) := by
  have hq : 0 ≤ D.radius ^ 2 - (x - D.center.re) ^ 2 := by nlinarith [hx.1, hx.2]
  have hs0 : 0 ≤ halfChordAt D x := Real.sqrt_nonneg _
  have hsq : halfChordAt D x ^ 2 = D.radius ^ 2 - (x - D.center.re) ^ 2 := Real.sq_sqrt hq
  ext y
  simp only [mem_ofPred_eq, mem_Icc, mem_disk_closed_iff]
  constructor
  · intro hy
    have habs : |y - D.center.im| ≤ halfChordAt D x :=
      Real.abs_le_sqrt (by linarith)
    have h12 := abs_le.mp habs
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    nlinarith

private lemma ofReal_eq_ofReal_max_zero (t : ℝ) :
    ENNReal.ofReal t = ENNReal.ofReal (max 0 t) := by
  by_cases ht : t ≤ 0
  · rw [max_eq_left ht, ENNReal.ofReal_eq_zero.mpr ht, ENNReal.ofReal_zero]
  · rw [max_eq_right (le_of_not_ge ht)]

/-- Measure of the vertical slice of `overlap3 D` at `x ∈ [xExtentLo D, xExtentHi D]`. -/
lemma overlap3_vertical_slice_volume (D : Fin 3 → Disk) {x : ℝ}
    (hx : x ∈ Icc (xExtentLo D) (xExtentHi D)) :
    volume {y : ℝ | (⟨x, y⟩ : ℂ) ∈ overlap3 D} = ENNReal.ofReal (chordHeight3 D x) := by
  have hx0 : x ∈ Icc ((D 0).center.re - (D 0).radius) ((D 0).center.re + (D 0).radius) :=
    ⟨le_trans (le_max_left _ _) hx.1, le_trans hx.2 (min_le_left _ _)⟩
  have hx1 : x ∈ Icc ((D 1).center.re - (D 1).radius) ((D 1).center.re + (D 1).radius) :=
    ⟨le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx.1,
      le_trans hx.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  have hx2 : x ∈ Icc ((D 2).center.re - (D 2).radius) ((D 2).center.re + (D 2).radius) :=
    ⟨le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx.1,
      le_trans hx.2 (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  let hi := min ((D 0).center.im + halfChordAt (D 0) x)
    (min ((D 1).center.im + halfChordAt (D 1) x) ((D 2).center.im + halfChordAt (D 2) x))
  let lo := max ((D 0).center.im - halfChordAt (D 0) x)
    (max ((D 1).center.im - halfChordAt (D 1) x) ((D 2).center.im - halfChordAt (D 2) x))
  have hset : {y : ℝ | (⟨x, y⟩ : ℂ) ∈ overlap3 D} = Icc lo hi := by
    have h0 := disk_vertical_slice (D 0) hx0
    have h1 := disk_vertical_slice (D 1) hx1
    have h2 := disk_vertical_slice (D 2) hx2
    ext y
    change ((⟨x, y⟩ : ℂ) ∈ (D 0).closed ∧ (⟨x, y⟩ : ℂ) ∈ (D 1).closed) ∧
        (⟨x, y⟩ : ℂ) ∈ (D 2).closed ↔ lo ≤ y ∧ y ≤ hi
    rw [show (⟨x, y⟩ : ℂ) ∈ (D 0).closed ↔ y ∈ {y : ℝ | (⟨x, y⟩ : ℂ) ∈ (D 0).closed} from Iff.rfl,
      show (⟨x, y⟩ : ℂ) ∈ (D 1).closed ↔ y ∈ {y : ℝ | (⟨x, y⟩ : ℂ) ∈ (D 1).closed} from Iff.rfl,
      show (⟨x, y⟩ : ℂ) ∈ (D 2).closed ↔ y ∈ {y : ℝ | (⟨x, y⟩ : ℂ) ∈ (D 2).closed} from Iff.rfl,
      h0, h1, h2]
    simp only [mem_Icc, lo, hi, max_le_iff, le_min_iff]
    tauto
  rw [hset, Real.volume_Icc, chordHeight3]
  exact ofReal_eq_ofReal_max_zero (hi - lo)

private lemma not_mem_disk_of_x_outside (D : Disk) {x y : ℝ}
    (hx : x ∉ Icc (D.center.re - D.radius) (D.center.re + D.radius)) :
    (⟨x, y⟩ : ℂ) ∉ D.closed := by
  rw [mem_disk_closed_iff, not_le]
  have h : x < D.center.re - D.radius ∨ D.center.re + D.radius < x := by
    by_contra h'
    push Not at h'
    exact hx ⟨h'.1, h'.2⟩
  rcases h with h | h <;> nlinarith [sq_nonneg (y - D.center.im), D.radius_pos]

private lemma overlap3_vertical_slice_volume_all (D : Fin 3 → Disk) (x : ℝ) :
    volume {y : ℝ | (⟨x, y⟩ : ℂ) ∈ overlap3 D} =
      (Icc (xExtentLo D) (xExtentHi D)).indicator
        (fun x => ENNReal.ofReal (chordHeight3 D x)) x := by
  by_cases hx : x ∈ Icc (xExtentLo D) (xExtentHi D)
  · rw [indicator_of_mem hx, overlap3_vertical_slice_volume D hx]
  · rw [indicator_of_notMem hx]
    have hsub : ∃ k : Fin 3, x ∉ Icc ((D k).center.re - (D k).radius)
        ((D k).center.re + (D k).radius) := by
      by_contra hall
      push Not at hall
      have h0 := hall 0
      have h1 := hall 1
      have h2 := hall 2
      exact hx ⟨max_le h0.1 (max_le h1.1 h2.1), le_min h0.2 (le_min h1.2 h2.2)⟩
    have hemp : {y : ℝ | (⟨x, y⟩ : ℂ) ∈ overlap3 D} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hy
      rcases hsub with ⟨k, hk⟩
      have hmem : (⟨x, y⟩ : ℂ) ∈ (D k).closed := by
        fin_cases k
        · exact hy.1.1
        · exact hy.1.2
        · exact hy.2
      exact not_mem_disk_of_x_outside (D k) hk hmem
    rw [hemp, measure_empty]

/-- **Independent chord-quadrature formula** (Paper Sect. 3.1, L312; `core.py:reference_area`):
the area of `D₀ ∩ D₁ ∩ D₂` equals the 1D integral of `chordHeight3 D` over
`[xExtentLo D, xExtentHi D]` (or `0` when `xExtentHi D ≤ xExtentLo D`). -/
theorem area_overlap3_eq_chord_integral (D : Fin 3 → Disk) :
    area (overlap3 D) =
      if xExtentLo D < xExtentHi D then
        ∫ x in (xExtentLo D)..(xExtentHi D), chordHeight3 D x
      else 0 := by
  have hS : MeasurableSet (overlap3 D) :=
    ((isClosed_closedBall.inter isClosed_closedBall).inter isClosed_closedBall).measurableSet
  have hmp : MeasurePreserving Complex.measurableEquivRealProd.symm volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  let T : Set (ℝ × ℝ) := Complex.measurableEquivRealProd.symm ⁻¹' overlap3 D
  have hT : MeasurableSet T := hmp.measurable hS
  have hvol : volume (overlap3 D) = volume T := by
    simpa [T] using (hmp.measure_preimage hS.nullMeasurableSet).symm
  have hpre : ∀ x : ℝ, Prod.mk x ⁻¹' T = {y : ℝ | (⟨x, y⟩ : ℂ) ∈ overlap3 D} := by
    intro x; ext y; rfl
  rw [area, measureReal_def, hvol, Measure.volume_eq_prod, Measure.prod_apply hT]
  simp_rw [hpre]
  rw [lintegral_congr (overlap3_vertical_slice_volume_all D),
    lintegral_indicator measurableSet_Icc]
  split_ifs with hlt
  · have hcont : Continuous (chordHeight3 D) := by
      unfold chordHeight3 halfChordAt
      fun_prop
    have hint : IntegrableOn (chordHeight3 D) (Icc (xExtentLo D) (xExtentHi D)) :=
      hcont.integrableOn_Icc
    have hnn : 0 ≤ᵐ[volume.restrict (Icc (xExtentLo D) (xExtentHi D))] chordHeight3 D :=
      ae_of_all _ fun x => le_max_left 0 _
    have hnn_int : 0 ≤ ∫ x in Icc (xExtentLo D) (xExtentHi D), chordHeight3 D x :=
      integral_nonneg fun x => show 0 ≤ chordHeight3 D x from le_max_left 0 _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ENNReal.toReal_ofReal hnn_int,
      intervalIntegral.integral_of_le hlt.le,
      integral_Icc_eq_integral_Ioc]
  · have hle : xExtentHi D ≤ xExtentLo D := le_of_not_gt hlt
    have hzero : volume (Icc (xExtentLo D) (xExtentHi D)) = 0 := by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]
      linarith
    rw [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure, ENNReal.toReal_zero]

end Reuleaux
