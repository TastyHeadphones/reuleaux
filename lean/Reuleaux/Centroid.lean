import Reuleaux.Defs
import Reuleaux.Prelim
import Reuleaux.Taylor
import Reuleaux.ArcGeometry
import TauCeti.Analysis.Green.Jordan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Circular Segment Centroid, Power-Series Remainder, and Composite Region Centroid

Proves Item 10 (Paper Sect. 2.6, Eq. (6), L284–300; `core.py:566–586, 631–664`):
* Exact 2D area and first-moment integrals of a circular segment of radius `r` and half-angle
  `φ ∈ (0, π)`, proving Paper Eq. (6):
    `e = r [4 sin³ φ / (3 (2φ - sin 2φ)) - cos φ]`.
* Exact rational Taylor expansion up to `φ²⁰` matching `core.py:_E_SERIES` (`φ²/5 - 13φ⁴/1050 + …`)
  with a rigorous explicit error bound for `0 < φ < 0.5`.
* Composite centroid decomposition (triangle fan of the vertex polygon plus circular segments,
  relative to basepoint `p`, via Green's first-moment formulas) and exact full-disc centroid.
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace Reuleaux

/-- Standard circular segment of radius `r` and half-angle `φ`, centred on the positive real axis:
`{z ∈ ℂ | ‖z‖ ≤ r ∧ r cos φ ≤ z.re}`. -/
def standardSegment (r φ : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ ≤ r ∧ r * Real.cos φ ≤ z.re}

/-! ### Helper lemmas for standard circular segment integrals -/

private lemma measurableSet_standardSegment (r φ : ℝ) :
    MeasurableSet (standardSegment r φ) :=
  (isClosed_le continuous_norm continuous_const).measurableSet.inter
    (isClosed_le continuous_const Complex.continuous_re).measurableSet

private lemma volume_standardSegment_lt_top (r φ : ℝ) :
    volume (standardSegment r φ) < ⊤ := by
  have hsub : standardSegment r φ ⊆ Metric.closedBall (0 : ℂ) r := by
    intro z hz
    simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
  exact (measure_mono hsub).trans_lt measure_closedBall_lt_top

private lemma mem_standardSegment_iff_prod {r φ : ℝ} (hr : 0 < r) (z : ℂ) :
    z ∈ standardSegment r φ ↔
      r * Real.cos φ ≤ z.re ∧ z.re ≤ r ∧
        -Real.sqrt (r ^ 2 - z.re ^ 2) ≤ z.im ∧ z.im ≤ Real.sqrt (r ^ 2 - z.re ^ 2) := by
  simp only [standardSegment, mem_ofPred_eq]
  have hnorm : ‖z‖ ≤ r ↔ z.re ^ 2 + z.im ^ 2 ≤ r ^ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg z) hr.le, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring_nf
  rw [hnorm]
  constructor
  · rintro ⟨hsq, hlo⟩
    have hre_sq : z.re ^ 2 ≤ r ^ 2 := by nlinarith
    have hre_le : z.re ≤ r := by nlinarith
    have him_sq : z.im ^ 2 ≤ r ^ 2 - z.re ^ 2 := by linarith
    have habs : |z.im| ≤ Real.sqrt (r ^ 2 - z.re ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt him_sq
    exact ⟨hlo, hre_le, (abs_le.mp habs).1, (abs_le.mp habs).2⟩
  · rintro ⟨hlo, hre_le, hy_lo, hy_hi⟩
    have habs : |z.im| ≤ Real.sqrt (r ^ 2 - z.re ^ 2) := abs_le.mpr ⟨hy_lo, hy_hi⟩
    have hre_lo : -r ≤ z.re := by
      have hc : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
      nlinarith
    have hnn : 0 ≤ r ^ 2 - z.re ^ 2 := by nlinarith
    have him_sq : z.im ^ 2 ≤ r ^ 2 - z.re ^ 2 := by
      have h := sq_le_sq₀ (abs_nonneg z.im) (Real.sqrt_nonneg _) |>.mpr habs
      simpa [sq_abs, Real.sq_sqrt hnn] using h
    exact ⟨by linarith, hlo⟩

private lemma setIntegral_standardSegment {r φ : ℝ} (hr : 0 < r) (_hφ0 : 0 < φ) (_hφ1 : φ < Real.pi)
    {g : ℝ → ℝ → ℝ} (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) :
    (∫ z in standardSegment r φ, g z.re z.im) =
      ∫ x in (r * Real.cos φ)..r,
        ∫ y in (-Real.sqrt (r ^ 2 - x ^ 2))..(Real.sqrt (r ^ 2 - x ^ 2)), g x y := by
  set S : Set ℂ := standardSegment r φ
  set S' : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | r * Real.cos φ ≤ p.1 ∧ p.1 ≤ r ∧
      -Real.sqrt (r ^ 2 - p.1 ^ 2) ≤ p.2 ∧ p.2 ≤ Real.sqrt (r ^ 2 - p.1 ^ 2)}
  have hS_meas : MeasurableSet S := measurableSet_standardSegment r φ
  have hpre : Complex.measurableEquivRealProd ⁻¹' S' = S := by
    ext z
    exact (mem_standardSegment_iff_prod hr z).symm
  have hS'_meas : MeasurableSet S' := by
    have h1 : MeasurableSet {p : ℝ × ℝ | r * Real.cos φ ≤ p.1} :=
      isClosed_le continuous_const continuous_fst |>.measurableSet
    have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ r} :=
      isClosed_le continuous_fst continuous_const |>.measurableSet
    have hcs : Continuous (fun p : ℝ × ℝ => Real.sqrt (r ^ 2 - p.1 ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))
    have h3 : MeasurableSet {p : ℝ × ℝ | -Real.sqrt (r ^ 2 - p.1 ^ 2) ≤ p.2} :=
      isClosed_le hcs.neg continuous_snd |>.measurableSet
    have h4 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ Real.sqrt (r ^ 2 - p.1 ^ 2)} :=
      isClosed_le continuous_snd hcs |>.measurableSet
    exact h1.inter (h2.inter (h3.inter h4))
  have hcomp : IsCompact S :=
    (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_re))
      (fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1)
  have hint_S : IntegrableOn (fun z : ℂ => g z.re z.im) S volume :=
    (hg.comp (Complex.continuous_re.prodMk Complex.continuous_im)).continuousOn.integrableOn_compact
      hcomp
  have hint_ind : Integrable (S'.indicator (fun p : ℝ × ℝ => g p.1 p.2))
      (volume.prod volume) := by
    have hmp : MeasurePreserving Complex.measurableEquivRealProd volume (volume.prod volume) :=
      Complex.volume_preserving_equiv_real_prod
    have hind_eq : (fun z : ℂ => S'.indicator (fun p : ℝ × ℝ => g p.1 p.2)
          (Complex.measurableEquivRealProd z)) =
        S.indicator (fun z : ℂ => g z.re z.im) := by
      ext z
      by_cases hz : z ∈ S
      · have hz' : Complex.measurableEquivRealProd z ∈ S' := by rwa [← hpre] at hz
        simp only [Complex.measurableEquivRealProd_apply, Set.indicator_of_mem hz] at hz' ⊢
        exact Set.indicator_of_mem hz' (fun p : ℝ × ℝ => g p.1 p.2)
      · have hz' : Complex.measurableEquivRealProd z ∉ S' := by rwa [← hpre] at hz
        simp only [Complex.measurableEquivRealProd_apply, Set.indicator_of_notMem hz] at hz' ⊢
        exact Set.indicator_of_notMem hz' (fun p : ℝ × ℝ => g p.1 p.2)
    have hcomp : Integrable (fun z : ℂ => S'.indicator (fun p : ℝ × ℝ => g p.1 p.2)
          (Complex.measurableEquivRealProd z)) volume := by
      rw [hind_eq]; exact hint_S.integrable_indicator hS_meas
    exact (hmp.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).mp hcomp
  have hstep1 : (∫ z in S, g z.re z.im) =
      ∫ p : ℝ × ℝ, S'.indicator (fun q => g q.1 q.2) p ∂(volume.prod volume) := by
    have hmp : MeasurePreserving Complex.measurableEquivRealProd volume (volume.prod volume) :=
      Complex.volume_preserving_equiv_real_prod
    rw [← integral_indicator hS_meas]
    have h := hmp.integral_comp Complex.measurableEquivRealProd.measurableEmbedding
      (S'.indicator (fun q => g q.1 q.2))
    rw [← h]
    congr 1; ext z
    by_cases hz : z ∈ S
    · have hz' : Complex.measurableEquivRealProd z ∈ S' := by rwa [← hpre] at hz
      simp only [Complex.measurableEquivRealProd_apply, Set.indicator_of_mem hz] at hz' ⊢
      exact (Set.indicator_of_mem hz' (fun q : ℝ × ℝ => g q.1 q.2)).symm
    · have hz' : Complex.measurableEquivRealProd z ∉ S' := by rwa [← hpre] at hz
      simp only [Complex.measurableEquivRealProd_apply, Set.indicator_of_notMem hz] at hz' ⊢
      exact (Set.indicator_of_notMem hz' (fun q : ℝ × ℝ => g q.1 q.2)).symm
  rw [hstep1, MeasureTheory.integral_prod _ hint_ind]
  have ha_le : r * Real.cos φ ≤ r := by nlinarith [Real.cos_le_one φ]
  have hinner (x : ℝ) :
      (∫ y : ℝ, S'.indicator (fun q => g q.1 q.2) (x, y)) =
        (Icc (r * Real.cos φ) r).indicator
          (fun x => ∫ y in (-Real.sqrt (r ^ 2 - x ^ 2))..(Real.sqrt (r ^ 2 - x ^ 2)), g x y) x := by
    by_cases hx : x ∈ Icc (r * Real.cos φ) r
    · rw [Set.indicator_of_mem hx]
      have hs_nn : 0 ≤ Real.sqrt (r ^ 2 - x ^ 2) := Real.sqrt_nonneg _
      have hslice : (fun y : ℝ => S'.indicator (fun q => g q.1 q.2) (x, y)) =
          (Icc (-Real.sqrt (r ^ 2 - x ^ 2)) (Real.sqrt (r ^ 2 - x ^ 2))).indicator (g x) := by
        ext y
        have hmem : (x, y) ∈ S' ↔
            y ∈ Icc (-Real.sqrt (r ^ 2 - x ^ 2)) (Real.sqrt (r ^ 2 - x ^ 2)) := by
          simp [S', hx.1, hx.2]
        by_cases hy : y ∈ Icc (-Real.sqrt (r ^ 2 - x ^ 2)) (Real.sqrt (r ^ 2 - x ^ 2))
        · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.mpr hy)]
        · simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hmem.mp hy)]
      rw [hslice, integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -Real.sqrt (r ^ 2 - x ^ 2) ≤ _)]
    · rw [Set.indicator_of_notMem hx]
      have hzero : ∀ y : ℝ, S'.indicator (fun q => g q.1 q.2) (x, y) = 0 := by
        intro y
        have hn : (x, y) ∉ S' := fun h => hx ⟨h.1, h.2.1⟩
        simp [Set.indicator_of_notMem hn]
      simp [hzero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha_le]

private lemma sin_pos_Ioo_pi {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < Real.pi) : 0 < Real.sin φ :=
  Real.sin_pos_of_pos_of_lt_pi hφ0 hφ1

private lemma sqrt_r_sq_sub_cos_sq {r φ : ℝ} (hr : 0 < r) (hφ0 : 0 < φ) (hφ1 : φ < Real.pi) :
    Real.sqrt (r ^ 2 - (r * Real.cos φ) ^ 2) = r * Real.sin φ := by
  have heq : r ^ 2 - (r * Real.cos φ) ^ 2 = (r * Real.sin φ) ^ 2 := by
    have h := Real.sin_sq_add_cos_sq φ
    nlinarith
  rw [heq, Real.sqrt_sq (by nlinarith [sin_pos_Ioo_pi hφ0 hφ1])]

/-- Area of the standard circular segment equals `segArea r (2φ) = r²/2 (2φ - sin 2φ)`. -/
theorem area_standardSegment {r φ : ℝ} (hr : 0 < r) (hφ0 : 0 < φ) (hφ1 : φ < Real.pi) :
    area (standardSegment r φ) = segArea r (2 * φ) := by
  have h1 : area (standardSegment r φ) = ∫ z in standardSegment r φ, (1 : ℝ) := by
    simp [area, Measure.real]
  rw [h1, setIntegral_standardSegment hr hφ0 hφ1 (g := fun _ _ => (1 : ℝ)) continuous_const]
  have hinner (x : ℝ) :
      (∫ _y in (-Real.sqrt (r ^ 2 - x ^ 2))..(Real.sqrt (r ^ 2 - x ^ 2)), (1 : ℝ)) =
        2 * Real.sqrt (r ^ 2 - x ^ 2) := by
    simp [intervalIntegral.integral_const]; ring
  simp_rw [hinner]
  set F : ℝ → ℝ := fun x => x * Real.sqrt (r ^ 2 - x ^ 2) + r ^ 2 * Real.arcsin (x / r)
  have ha_lt : r * Real.cos φ < r := by
    have hc : Real.cos φ < 1 := by
      have : Real.cos φ ≤ 1 := Real.cos_le_one φ
      by_contra h
      have hc1 : Real.cos φ = 1 := le_antisymm this (not_lt.mp h)
      have hs0 : Real.sin φ = 0 := by
        have := Real.sin_sq_add_cos_sq φ
        nlinarith
      linarith [sin_pos_Ioo_pi hφ0 hφ1]
    nlinarith
  have hF_cont : ContinuousOn F (Icc (r * Real.cos φ) r) := by
    refine Continuous.continuousOn ?_
    exact (continuous_id.mul (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_id.pow 2)))).add
      (continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const r)))
  have hF_deriv : ∀ x ∈ Ioo (r * Real.cos φ) r,
      HasDerivAt F (2 * Real.sqrt (r ^ 2 - x ^ 2)) x := by
    intro x hx
    have hx_lo : -r < x := by
      have hc : -1 < Real.cos φ := by
        have hle : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
        by_contra h
        have hc1 : Real.cos φ = -1 := le_antisymm (not_lt.mp h) hle
        have hs0 : Real.sin φ = 0 := by
          have := Real.sin_sq_add_cos_sq φ
          nlinarith
        linarith [sin_pos_Ioo_pi hφ0 hφ1]
      nlinarith [hx.1]
    have hx_hi : x < r := hx.2
    have hpos : 0 < r ^ 2 - x ^ 2 := by nlinarith
    have hsq_pos : 0 < Real.sqrt (r ^ 2 - x ^ 2) := Real.sqrt_pos.mpr hpos
    have hne1 : x / r ≠ -1 := by
      intro h; have : x = -r := by field_simp [hr.ne'] at h; linarith
      linarith
    have hne2 : x / r ≠ 1 := by
      intro h; have : x = r := by field_simp [hr.ne'] at h; linarith
      linarith
    have hpoly : HasDerivAt (fun t : ℝ => r ^ 2 - t ^ 2) (-2 * x) x := by
      have h := (hasDerivAt_pow 2 x).const_sub (r ^ 2)
      convert h using 1; ring
    have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (r ^ 2 - t ^ 2))
        (-x / Real.sqrt (r ^ 2 - x ^ 2)) x := by
      have h := hpoly.sqrt hpos.ne'
      convert h using 1; field_simp [hsq_pos.ne']
    have hprod : HasDerivAt (fun t : ℝ => t * Real.sqrt (r ^ 2 - t ^ 2))
        (1 * Real.sqrt (r ^ 2 - x ^ 2) + x * (-x / Real.sqrt (r ^ 2 - x ^ 2))) x :=
      (hasDerivAt_id x).mul hsqrt
    have harcsin : HasDerivAt (fun t : ℝ => r ^ 2 * Real.arcsin (t / r))
        (r ^ 2 * ((Real.sqrt (1 - (x / r) ^ 2))⁻¹ * (1 / r))) x := by
      have hdiv : HasDerivAt (fun t : ℝ => t / r) (1 / r) x :=
        (hasDerivAt_id x).div_const r
      have hc := ((Real.hasDerivAt_arcsin hne1 hne2).comp x hdiv).const_mul (r ^ 2)
      rw [one_div] at hc
      exact hc
    have hsum := hprod.add harcsin
    convert hsum using 1
    have hsq_eq : Real.sqrt (1 - (x / r) ^ 2) = Real.sqrt (r ^ 2 - x ^ 2) / r := by
      have h : 1 - (x / r) ^ 2 = (r ^ 2 - x ^ 2) / r ^ 2 := by field_simp [hr.ne']
      rw [h, Real.sqrt_div hpos.le, Real.sqrt_sq hr.le]
    rw [hsq_eq]
    have hsq_sq : Real.sqrt (r ^ 2 - x ^ 2) ^ 2 = r ^ 2 - x ^ 2 := Real.sq_sqrt hpos.le
    field_simp [hr.ne', hsq_pos.ne']
    nlinarith
  have hint : IntervalIntegrable (fun x : ℝ => 2 * Real.sqrt (r ^ 2 - x ^ 2)) volume
      (r * Real.cos φ) r :=
    (continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_id.pow 2)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha_lt.le hF_cont hF_deriv hint]
  simp only [F, sub_self, Real.sqrt_zero, mul_zero, zero_add]
  rw [div_self hr.ne', Real.arcsin_one]
  rw [sqrt_r_sq_sub_cos_sq hr hφ0 hφ1]
  have hcos_div : r * Real.cos φ / r = Real.cos φ := by field_simp [hr.ne']
  rw [hcos_div, ← Real.sin_pi_div_two_sub φ, Real.arcsin_sin (by linarith) (by linarith)]
  rw [segArea, Real.sin_two_mul, Real.sin_pi_div_two_sub]
  ring

/-- First x-moment of the standard circular segment: `∫_S x dA = (2/3) r³ sin³ φ`. -/
theorem firstMomentX_standardSegment {r φ : ℝ} (hr : 0 < r) (hφ0 : 0 < φ) (hφ1 : φ < Real.pi) :
    ∫ z in standardSegment r φ, z.re = (2 / 3 : ℝ) * r ^ 3 * Real.sin φ ^ 3 := by
  rw [setIntegral_standardSegment hr hφ0 hφ1 (g := fun x _ => x) continuous_fst]
  have hinner (x : ℝ) :
      (∫ _y in (-Real.sqrt (r ^ 2 - x ^ 2))..(Real.sqrt (r ^ 2 - x ^ 2)), x) =
        2 * x * Real.sqrt (r ^ 2 - x ^ 2) := by
    simp [intervalIntegral.integral_const]; ring
  simp_rw [hinner]
  set G : ℝ → ℝ := fun x => -(2 / 3 : ℝ) * (r ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - x ^ 2)
  have ha_le : r * Real.cos φ ≤ r := by nlinarith [Real.cos_le_one φ]
  have hG_cont : ContinuousOn G (Icc (r * Real.cos φ) r) := by
    refine Continuous.continuousOn ?_
    have hpoly : Continuous (fun x : ℝ => r ^ 2 - x ^ 2) :=
      continuous_const.sub (continuous_id.pow 2)
    exact (continuous_const.mul hpoly).mul (Real.continuous_sqrt.comp hpoly)
  have hG_deriv : ∀ x ∈ Ioo (r * Real.cos φ) r,
      HasDerivAt G (2 * x * Real.sqrt (r ^ 2 - x ^ 2)) x := by
    intro x hx
    have hx_lo : -r < x := by nlinarith [Real.neg_one_le_cos φ, hx.1]
    have hx_hi : x < r := hx.2
    have hpos : 0 < r ^ 2 - x ^ 2 := by nlinarith
    have hsq_pos : 0 < Real.sqrt (r ^ 2 - x ^ 2) := Real.sqrt_pos.mpr hpos
    have hpoly : HasDerivAt (fun t : ℝ => r ^ 2 - t ^ 2) (-2 * x) x := by
      have h := (hasDerivAt_pow 2 x).const_sub (r ^ 2)
      convert h using 1; ring
    have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (r ^ 2 - t ^ 2))
        (-x / Real.sqrt (r ^ 2 - x ^ 2)) x := by
      have h := hpoly.sqrt hpos.ne'
      convert h using 1; field_simp [hsq_pos.ne']
    have h := (hpoly.mul hsqrt).const_mul (-(2 / 3 : ℝ))
    have hfun_eq : G = fun y => -(2 / 3 : ℝ) * ((r ^ 2 - y ^ 2) * Real.sqrt (r ^ 2 - y ^ 2)) := by
      ext y; simp [G, mul_assoc]
    rw [hfun_eq]
    convert h using 1
    have hsq_sq : Real.sqrt (r ^ 2 - x ^ 2) ^ 2 = r ^ 2 - x ^ 2 := Real.sq_sqrt hpos.le
    have hsq_ne : Real.sqrt (r ^ 2 - x ^ 2) ≠ 0 := hsq_pos.ne'
    have hdiv : (r ^ 2 - x ^ 2) * (-x / Real.sqrt (r ^ 2 - x ^ 2)) =
        -x * Real.sqrt (r ^ 2 - x ^ 2) := by
      calc (r ^ 2 - x ^ 2) * (-x / Real.sqrt (r ^ 2 - x ^ 2))
          = (Real.sqrt (r ^ 2 - x ^ 2) ^ 2) * (-x / Real.sqrt (r ^ 2 - x ^ 2)) := by rw [hsq_sq]
        _ = -x * Real.sqrt (r ^ 2 - x ^ 2) := by field_simp [hsq_ne]
    rw [hdiv]; ring
  have hint : IntervalIntegrable (fun x : ℝ => 2 * x * Real.sqrt (r ^ 2 - x ^ 2)) volume
      (r * Real.cos φ) r :=
    ((continuous_const.mul continuous_id).mul (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_id.pow 2)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha_le hG_cont hG_deriv hint]
  simp only [G, sub_self, Real.sqrt_zero, mul_zero, zero_sub]
  rw [sqrt_r_sq_sub_cos_sq hr hφ0 hφ1]
  have hsq : r ^ 2 - (r * Real.cos φ) ^ 2 = r ^ 2 * Real.sin φ ^ 2 := by
    have h := Real.sin_sq_add_cos_sq φ
    nlinarith
  rw [hsq]
  ring

/-- First y-moment of the standard circular segment vanishes by reflection symmetry. -/
theorem firstMomentY_standardSegment {r φ : ℝ} (hr : 0 < r) (hφ0 : 0 < φ) (hφ1 : φ < Real.pi) :
    ∫ z in standardSegment r φ, z.im = 0 := by
  rw [setIntegral_standardSegment hr hφ0 hφ1 (g := fun _ y => y) continuous_snd]
  have hinner (x : ℝ) :
      (∫ y in (-Real.sqrt (r ^ 2 - x ^ 2))..(Real.sqrt (r ^ 2 - x ^ 2)), y) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => y ^ 2 / 2) (f' := fun y : ℝ => y)
      (a := -Real.sqrt (r ^ 2 - x ^ 2)) (b := Real.sqrt (r ^ 2 - x ^ 2))
      (fun y _ => by
        convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring)
      (continuous_id.intervalIntegrable _ _)
    rw [h]; ring
  simp_rw [hinner]
  simp

/-- **Paper Eq. (6) (segment centroid offset)**: the centroid of a circular segment of radius `r`
and half-angle `φ ∈ (0, π)` lies on its axis beyond the chord midpoint `r cos φ` by
`r [4 sin³ φ / (3 (2φ - sin 2φ)) - cos φ]`. -/
theorem centroid_standardSegment {r φ : ℝ} (hr : 0 < r) (hφ0 : 0 < φ) (hφ1 : φ < Real.pi) :
    (∫ z in standardSegment r φ, z.re) / area (standardSegment r φ) - r * Real.cos φ =
      r * centroidOffsetUnit φ := by
  rw [firstMomentX_standardSegment hr hφ0 hφ1, area_standardSegment hr hφ0 hφ1,
    segArea, centroidOffsetUnit]
  have hden : 0 < 2 * φ - Real.sin (2 * φ) := sinDiff_pos (by linarith)
  field_simp [hr.ne', hden.ne']
  ring

/-! ### Taylor remainder bounds for `centroidOffsetUnit` -/

/-- Exact trigonometric numerator identity used to prove the rational Taylor series of `e(φ)/r`:
`(4/3) sin³ φ - (2φ - sin 2φ) cos φ = (3/2) sin φ + (1/6) sin(3φ) - 2φ cos φ`. -/
theorem centroidOffset_numerator_trig_identity (φ : ℝ) :
    (4 / 3 : ℝ) * Real.sin φ ^ 3 - (2 * φ - Real.sin (2 * φ)) * Real.cos φ =
      (3 / 2 : ℝ) * Real.sin φ + (1 / 6 : ℝ) * Real.sin (3 * φ) - 2 * φ * Real.cos φ := by
  rw [Real.sin_three_mul, Real.sin_two_mul]
  have h := Real.sin_sq_add_cos_sq φ
  linear_combination (2 * Real.sin φ) * h

private def cOffsetSinP (m : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m,
    (-1 : ℝ) ^ j * θ ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)

private def cOffsetCosP (m : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m,
    (-1 : ℝ) ^ j * θ ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)

private lemma hasDerivAt_cOffsetCosP_succ (m : ℕ) (θ : ℝ) :
    HasDerivAt (cOffsetCosP (m + 1)) (-cOffsetSinP m θ) θ := by
  unfold cOffsetCosP cOffsetSinP
  have hfun :
      (fun x : ℝ => ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)) =
      (fun x : ℝ => (∑ j ∈ Finset.range m,
        (-1 : ℝ) ^ (j + 1) * x ^ (2 * j + 2) / (Nat.factorial (2 * j + 2) : ℝ)) + 1) := by
    ext x; rw [Finset.sum_range_succ']; simp [mul_add]
  rw [hfun]
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ j ∈ Finset.range m,
        (-1 : ℝ) ^ (j + 1) * x ^ (2 * j + 2) / (Nat.factorial (2 * j + 2) : ℝ))
      (-∑ j ∈ Finset.range m,
        (-1 : ℝ) ^ j * θ ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) θ := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h := (hasDerivAt_pow (2 * j + 2) θ).const_mul ((-1 : ℝ) ^ (j + 1)) |>.div_const
      (Nat.factorial (2 * j + 2) : ℝ)
    convert h using 1
    have hpos : (2 * j + 2 : ℝ) ≠ 0 := by positivity
    rw [show 2 * j + 2 - 1 = 2 * j + 1 by omega, pow_succ,
      Nat.factorial_succ (2 * j + 1), Nat.cast_mul]
    field_simp [hpos]
    rw [pow_succ]; ring
  simpa using hsum.add_const (1 : ℝ)

private lemma cos_taylor_alternating_bound (m : ℕ) (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ (-1 : ℝ) ^ (m + 1) * (Real.cos θ - cOffsetCosP (m + 1) θ) ∧
      (-1 : ℝ) ^ (m + 1) * (Real.cos θ - cOffsetCosP (m + 1) θ) ≤
        θ ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ) := by
  set f : ℝ → ℝ := fun t => (-1 : ℝ) ^ (m + 1) * (Real.cos t - cOffsetCosP (m + 1) t)
  set g : ℝ → ℝ := fun t => (-1 : ℝ) ^ m * (Real.sin t - cOffsetSinP m t)
  have hderiv : ∀ t : ℝ, HasDerivAt f (g t) t := by
    intro t
    have h := ((Real.hasDerivAt_cos t).sub (hasDerivAt_cOffsetCosP_succ m t)).const_mul
      ((-1 : ℝ) ^ (m + 1))
    convert h using 1
    rw [pow_succ]; ring
  have hf0 : f 0 = 0 := by
    simp only [f, Real.cos_zero, cOffsetCosP]
    rw [Finset.sum_range_succ']
    simp
  have hg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t ∧ g t ≤ t ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) :=
    fun t ht => sin_taylor_alternating_bound m hm ht
  constructor
  · have hmono : MonotoneOn f (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hderiv t).deriv]; exact (hg t (le_of_lt (by simpa using ht))).1)
    rw [← hf0]; exact hmono (by simp) hθ hθ
  · set h : ℝ → ℝ := fun t => t ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ) - f t
    have hh_deriv : ∀ t : ℝ, HasDerivAt h
        (t ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) - g t) t := by
      intro t
      have hp := (hasDerivAt_pow (2 * m + 2) t).div_const (Nat.factorial (2 * m + 2) : ℝ)
      have hp' : HasDerivAt (fun x : ℝ => x ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ))
          (t ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) t := by
        convert hp using 1
        have hpos : (2 * m + 2 : ℝ) ≠ 0 := by positivity
        rw [show 2 * m + 2 - 1 = 2 * m + 1 by omega,
          Nat.factorial_succ (2 * m + 1), Nat.cast_mul]
        field_simp [hpos]
      exact hp'.sub (hderiv t)
    have hh0 : h 0 = 0 := by simp [h, hf0]
    have hmono : MonotoneOn h (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hh_deriv t).deriv]
          exact sub_nonneg.mpr (hg t (le_of_lt (by simpa using ht))).2)
    have := hmono (by simp) hθ hθ
    rw [hh0] at this
    linarith

private lemma abs_sin_sub_cOffsetSinP {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 ≤ θ) :
    |Real.sin θ - cOffsetSinP m θ| ≤ θ ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) := by
  have hb := sin_taylor_alternating_bound m hm hθ
  dsimp only at hb
  have habs : |(-1 : ℝ) ^ m * (Real.sin θ - cOffsetSinP m θ)| =
      |Real.sin θ - cOffsetSinP m θ| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← habs, abs_of_nonneg (by simpa only [cOffsetSinP] using hb.1)]
  simpa only [cOffsetSinP] using hb.2

private lemma abs_cos_sub_cOffsetCosP_succ {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 ≤ θ) :
    |Real.cos θ - cOffsetCosP (m + 1) θ| ≤ θ ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ) := by
  have hb := cos_taylor_alternating_bound m hm hθ
  have habs : |(-1 : ℝ) ^ (m + 1) * (Real.cos θ - cOffsetCosP (m + 1) θ)| =
      |Real.cos θ - cOffsetCosP (m + 1) θ| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← habs, abs_of_nonneg hb.1]
  exact hb.2

/-- Exact rational coefficients of `centroidOffsetSeries20` indexed by `i ∈ {0, ..., 9}`
(for `φ^(2i+2)`). -/
private def pCoeff : ℕ → ℝ
  | 0 => 1 / 5
  | 1 => -13 / 1050
  | 2 => 29 / 63000
  | 3 => -719 / 48510000
  | 4 => -120019 / 227026800000
  | 5 => -1627693 / 47675628000000
  | 6 => -930943 / 1246901040000000
  | 7 => 42489011893 / 711444326392800000000
  | 8 => 4420215962797 / 512239915002816000000000
  | 9 => 6294453727199447 / 10721181421008938880000000000
  | _ => 0

/-- Coefficient of `φ^(2j+1)` in `D_poly(φ) = 2φ - sin_12(2φ)`. -/
private def dCoeff (j : ℕ) : ℝ :=
  if j = 0 then 0 else -((-1 : ℝ) ^ j * (2 : ℝ) ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ))

/-- Coefficient of `φ^(2k+1)` in `N_poly(φ) = (3/2) sin_12(φ) + (1/6) sin_12(3φ) - 2φ cos_12(φ)`. -/
private def nCoeff (k : ℕ) : ℝ :=
  (3 / 2 : ℝ) * ((-1 : ℝ) ^ k / (Nat.factorial (2 * k + 1) : ℝ)) +
  (1 / 6 : ℝ) * ((-1 : ℝ) ^ k * (3 : ℝ) ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) -
  2 * ((-1 : ℝ) ^ k / (Nat.factorial (2 * k) : ℝ))

/-- Coefficient of `φ^(2m+1)` in `N_poly(φ) - D_poly(φ) * centroidOffsetSeries20(φ)`. -/
private def rCoeff (m : ℕ) : ℝ :=
  (if m < 12 then nCoeff m else 0) -
  ∑ i ∈ Finset.range 10, if i + 1 ≤ m ∧ m ≤ i + 12 then pCoeff i * dCoeff (m - i - 1) else 0

private lemma centroidOffsetSeries20_eq_sum (φ : ℝ) :
    centroidOffsetSeries20 φ = ∑ i ∈ Finset.range 10, pCoeff i * φ ^ (2 * i + 2) := by
  unfold centroidOffsetSeries20
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pCoeff]
  ring

private lemma dPoly_eq_sum (φ : ℝ) :
    2 * φ - cOffsetSinP 12 (2 * φ) = ∑ j ∈ Finset.range 12, dCoeff j * φ ^ (2 * j + 1) := by
  unfold cOffsetSinP
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ']
  have hl0 : (-1 : ℝ) ^ 0 * (2 * φ) ^ (2 * 0 + 1) / (Nat.factorial (2 * 0 + 1) : ℝ) = 2 * φ := by
    norm_num
  have hr0 : dCoeff 0 * φ ^ (2 * 0 + 1) = 0 := by simp [dCoeff]
  rw [hl0, hr0, add_zero]
  have h1 : 2 * φ - (∑ k ∈ Finset.range 11,
      (-1 : ℝ) ^ (k + 1) * (2 * φ) ^ (2 * (k + 1) + 1) /
        (Nat.factorial (2 * (k + 1) + 1) : ℝ) + 2 * φ) =
      -(∑ k ∈ Finset.range 11,
        (-1 : ℝ) ^ (k + 1) * (2 * φ) ^ (2 * (k + 1) + 1) /
          (Nat.factorial (2 * (k + 1) + 1) : ℝ)) := by ring
  rw [h1, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [dCoeff, Nat.succ_ne_zero, ↓reduceIte, mul_pow]
  ring

private lemma nPoly_eq_sum (φ : ℝ) :
    (3 / 2 : ℝ) * cOffsetSinP 12 φ + (1 / 6 : ℝ) * cOffsetSinP 12 (3 * φ) -
      2 * φ * cOffsetCosP 12 φ =
      ∑ k ∈ Finset.range 12, nCoeff k * φ ^ (2 * k + 1) := by
  unfold cOffsetSinP cOffsetCosP nCoeff
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow]
  have hp : φ * φ ^ (2 * k) = φ ^ (2 * k + 1) := by rw [pow_succ']
  ring_nf

private lemma poly_diff_eq_rSum (φ : ℝ) :
    ((3 / 2 : ℝ) * cOffsetSinP 12 φ + (1 / 6 : ℝ) * cOffsetSinP 12 (3 * φ) -
      2 * φ * cOffsetCosP 12 φ) -
      (2 * φ - cOffsetSinP 12 (2 * φ)) * centroidOffsetSeries20 φ =
      ∑ m ∈ Finset.range 22, rCoeff m * φ ^ (2 * m + 1) := by
  rw [nPoly_eq_sum, dPoly_eq_sum, centroidOffsetSeries20_eq_sum]
  have h1 : (∑ k ∈ Finset.range 12, nCoeff k * φ ^ (2 * k + 1)) =
      ∑ m ∈ Finset.range 22, (if m < 12 then nCoeff m else 0) * φ ^ (2 * m + 1) := by
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m; simp; omega
  have h2 : (∑ j ∈ Finset.range 12, dCoeff j * φ ^ (2 * j + 1)) *
      (∑ i ∈ Finset.range 10, pCoeff i * φ ^ (2 * i + 2)) =
      ∑ m ∈ Finset.range 22,
        (∑ i ∈ Finset.range 10,
          if i + 1 ≤ m ∧ m ≤ i + 12 then pCoeff i * dCoeff (m - i - 1) else 0) *
        φ ^ (2 * m + 1) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (i : ℕ) (hi : i ∈ Finset.range 10) :
        (∑ j ∈ Finset.range 12, dCoeff j * φ ^ (2 * j + 1) * (pCoeff i * φ ^ (2 * i + 2))) =
        ∑ m ∈ Finset.range 22,
          (if i + 1 ≤ m ∧ m ≤ i + 12 then pCoeff i * dCoeff (m - i - 1) else 0) *
          φ ^ (2 * m + 1) := by
      have hi10 : i < 10 := Finset.mem_range.mp hi
      have heq_sum :
          (∑ m ∈ Finset.range 22,
            (if i + 1 ≤ m ∧ m ≤ i + 12 then pCoeff i * dCoeff (m - i - 1) else 0) *
            φ ^ (2 * m + 1)) =
          ∑ m ∈ Finset.Ico (i + 1) (i + 13),
            pCoeff i * dCoeff (m - i - 1) * φ ^ (2 * m + 1) := by
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext m; simp; omega
      rw [heq_sum]
      refine Finset.sum_bij (fun j _ => j + i + 1) ?_ ?_ ?_ ?_
      · intro j hj
        have hj12 : j < 12 := Finset.mem_range.mp hj
        simp only [Finset.mem_Ico]; omega
      · intro j₁ _ j₂ _ h; omega
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        exact ⟨m - i - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        have hsub : j + i + 1 - i - 1 = j := by omega
        have hpow : φ ^ (2 * j + 1) * φ ^ (2 * i + 2) = φ ^ (2 * (j + i + 1) + 1) := by
          rw [← pow_add]
          exact congrArg (φ ^ ·) (by omega)
        rw [hsub, ← hpow]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => by simp only [rCoeff, sub_mul]

private lemma fact_val_0 : Nat.factorial 0 = 1 := rfl
private lemma fact_val_1 : Nat.factorial 1 = 1 := rfl
private lemma fact_val_2 : Nat.factorial 2 = 2 := rfl
private lemma fact_val_3 : Nat.factorial 3 = 6 := rfl
private lemma fact_val_4 : Nat.factorial 4 = 24 := rfl
private lemma fact_val_5 : Nat.factorial 5 = 120 := rfl
private lemma fact_val_6 : Nat.factorial 6 = 720 := rfl
private lemma fact_val_7 : Nat.factorial 7 = 5040 := rfl
private lemma fact_val_8 : Nat.factorial 8 = 40320 := rfl
private lemma fact_val_9 : Nat.factorial 9 = 362880 := rfl
private lemma fact_val_10 : Nat.factorial 10 = 3628800 := rfl
private lemma fact_val_11 : Nat.factorial 11 = 39916800 := by
  rw [show (11 : ℕ) = 10 + 1 from rfl, Nat.factorial_succ, fact_val_10]
private lemma fact_val_12 : Nat.factorial 12 = 479001600 := by
  rw [show (12 : ℕ) = 11 + 1 from rfl, Nat.factorial_succ, fact_val_11]
private lemma fact_val_13 : Nat.factorial 13 = 6227020800 := by
  rw [show (13 : ℕ) = 12 + 1 from rfl, Nat.factorial_succ, fact_val_12]
private lemma fact_val_14 : Nat.factorial 14 = 87178291200 := by
  rw [show (14 : ℕ) = 13 + 1 from rfl, Nat.factorial_succ, fact_val_13]
private lemma fact_val_15 : Nat.factorial 15 = 1307674368000 := by
  rw [show (15 : ℕ) = 14 + 1 from rfl, Nat.factorial_succ, fact_val_14]
private lemma fact_val_16 : Nat.factorial 16 = 20922789888000 := by
  rw [show (16 : ℕ) = 15 + 1 from rfl, Nat.factorial_succ, fact_val_15]
private lemma fact_val_17 : Nat.factorial 17 = 355687428096000 := by
  rw [show (17 : ℕ) = 16 + 1 from rfl, Nat.factorial_succ, fact_val_16]
private lemma fact_val_18 : Nat.factorial 18 = 6402373705728000 := by
  rw [show (18 : ℕ) = 17 + 1 from rfl, Nat.factorial_succ, fact_val_17]
private lemma fact_val_19 : Nat.factorial 19 = 121645100408832000 := by
  rw [show (19 : ℕ) = 18 + 1 from rfl, Nat.factorial_succ, fact_val_18]
private lemma fact_val_20 : Nat.factorial 20 = 2432902008176640000 := by
  rw [show (20 : ℕ) = 19 + 1 from rfl, Nat.factorial_succ, fact_val_19]
private lemma fact_val_21 : Nat.factorial 21 = 51090942171709440000 := by
  rw [show (21 : ℕ) = 20 + 1 from rfl, Nat.factorial_succ, fact_val_20]
private lemma fact_val_22 : Nat.factorial 22 = 1124000727777607680000 := by
  rw [show (22 : ℕ) = 21 + 1 from rfl, Nat.factorial_succ, fact_val_21]
private lemma fact_val_23 : Nat.factorial 23 = 25852016738884976640000 := by
  rw [show (23 : ℕ) = 22 + 1 from rfl, Nat.factorial_succ, fact_val_22]
private lemma fact_val_24 : Nat.factorial 24 = 620448401733239439360000 := by
  rw [show (24 : ℕ) = 23 + 1 from rfl, Nat.factorial_succ, fact_val_23]
private lemma fact_val_25 : Nat.factorial 25 = 15511210043330985984000000 := by
  rw [show (25 : ℕ) = 24 + 1 from rfl, Nat.factorial_succ, fact_val_24]

private lemma rCoeff_eq_zero_of_lt_12 (m : ℕ) (hm : m < 12) : rCoeff m = 0 := by
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨
      m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [rCoeff, nCoeff, dCoeff, pCoeff, Finset.sum_range_succ,
      fact_val_0, fact_val_1, fact_val_2, fact_val_3, fact_val_4, fact_val_5,
      fact_val_6, fact_val_7, fact_val_8, fact_val_9, fact_val_10, fact_val_11,
      fact_val_12, fact_val_13, fact_val_14, fact_val_15, fact_val_16, fact_val_17,
      fact_val_18, fact_val_19, fact_val_20, fact_val_21, fact_val_22, fact_val_23]

private lemma abs_rCoeff_le (m : ℕ) (hm1 : 12 ≤ m) (hm2 : m < 22) :
    |rCoeff m| ≤ (3 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) := by
  have hm_cases : m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨
      m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
    norm_num [rCoeff, nCoeff, dCoeff, pCoeff, Finset.sum_range_succ,
      fact_val_0, fact_val_1, fact_val_2, fact_val_3, fact_val_4, fact_val_5,
      fact_val_6, fact_val_7, fact_val_8, fact_val_9, fact_val_10, fact_val_11,
      fact_val_12, fact_val_13, fact_val_14, fact_val_15, fact_val_16, fact_val_17,
      fact_val_18, fact_val_19, fact_val_20, fact_val_21, fact_val_22, fact_val_23]

private lemma centroidOffsetSeries20_err_le_pow22 {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) :
    |centroidOffsetUnit φ - centroidOffsetSeries20 φ| ≤
      (7 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) * φ ^ 22 := by
  set D := 2 * φ - Real.sin (2 * φ)
  set N := (3 / 2 : ℝ) * Real.sin φ + (1 / 6 : ℝ) * Real.sin (3 * φ) - 2 * φ * Real.cos φ
  set Dp := 2 * φ - cOffsetSinP 12 (2 * φ)
  set Np := (3 / 2 : ℝ) * cOffsetSinP 12 φ + (1 / 6 : ℝ) * cOffsetSinP 12 (3 * φ) -
    2 * φ * cOffsetCosP 12 φ
  set P := centroidOffsetSeries20 φ
  have hD_pos : 0 < D := sinDiff_pos (by linarith)
  have hD_ge : φ ^ 3 ≤ D := by
    have hb := (sin_taylor_alternating_bound 2 (by omega) (by linarith : 0 ≤ 2 * φ)).2
    have hS : (∑ j ∈ Finset.range 2,
        (-1 : ℝ) ^ j * (2 * φ) ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) =
        2 * φ - (2 * φ) ^ 3 / 6 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]; ring
    rw [hS] at hb
    have hφ2 : φ ^ 2 ≤ 1 / 4 := by nlinarith
    have hφ3 : 0 ≤ φ ^ 3 := by positivity
    have hrem : (2 * φ) ^ 5 / (Nat.factorial 5 : ℝ) = φ ^ 3 * (4 * φ ^ 2 / 15) := by
      norm_num [Nat.factorial]; ring
    rw [hrem] at hb
    nlinarith
  have hunit_eq : centroidOffsetUnit φ - P = (N - D * P) / D := by
    have hnum := centroidOffset_numerator_trig_identity φ
    unfold centroidOffsetUnit
    change 4 * Real.sin φ ^ 3 / (3 * D) - Real.cos φ - P = (N - D * P) / D
    field_simp [hD_pos.ne']
    linear_combination 3 * hnum
  have hP_abs : |P| ≤ (1 : ℝ) / 10 := by
    rw [show P = ∑ i ∈ Finset.range 10, pCoeff i * φ ^ (2 * i + 2) from
      centroidOffsetSeries20_eq_sum φ]
    calc |∑ i ∈ Finset.range 10, pCoeff i * φ ^ (2 * i + 2)|
        ≤ ∑ i ∈ Finset.range 10, |pCoeff i * φ ^ (2 * i + 2)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range 10, |pCoeff i| * φ ^ (2 * i + 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hφ0.le _)]
      _ ≤ ∑ i ∈ Finset.range 10, |pCoeff i| * (1 / 2 : ℝ) ^ (2 * i + 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hφ0.le hφ1.le _) (abs_nonneg _)
      _ ≤ 1 / 10 := by norm_num [Finset.sum_range_succ, pCoeff]
  have hpoly_bound : |Np - Dp * P| ≤ (6 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) * φ ^ 25 := by
    rw [show Np - Dp * P = ∑ m ∈ Finset.range 22, rCoeff m * φ ^ (2 * m + 1) from
      poly_diff_eq_rSum φ]
    have hsplit : (∑ m ∈ Finset.range 22, rCoeff m * φ ^ (2 * m + 1)) =
        ∑ m ∈ Finset.Ico 12 22, rCoeff m * φ ^ (2 * m + 1) := by
      symm
      refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2) ?_
      intro m hm hnm
      have hm12 : m < 12 := by
        have := Finset.mem_range.mp hm
        simp only [Finset.mem_Ico, not_and, not_lt] at hnm
        by_contra h
        exact absurd this (not_lt.mpr (hnm (not_lt.mp h)))
      simp [rCoeff_eq_zero_of_lt_12 m hm12]
    rw [hsplit]
    calc |∑ m ∈ Finset.Ico 12 22, rCoeff m * φ ^ (2 * m + 1)|
        ≤ ∑ m ∈ Finset.Ico 12 22, |rCoeff m * φ ^ (2 * m + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ Finset.Ico 12 22, |rCoeff m| * φ ^ (2 * m + 1) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hφ0.le _)]
      _ ≤ ∑ m ∈ Finset.Ico 12 22,
            ((3 : ℝ) * (10 : ℝ) ^ (-14 : ℤ)) * (φ ^ 25 * (1 / 2 : ℝ) ^ (2 * (m - 12))) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 12 ≤ m := (Finset.mem_Ico.mp hm).1
          have hm2 : m < 22 := (Finset.mem_Ico.mp hm).2
          have hpow : φ ^ (2 * m + 1) = φ ^ 25 * φ ^ (2 * (m - 12)) := by
            rw [← pow_add]
            exact congrArg (φ ^ ·) (by omega)
          rw [hpow]
          refine mul_le_mul (abs_rCoeff_le m hm1 hm2) ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hφ0.le hφ1.le _) (by positivity)
      _ = ((3 : ℝ) * (10 : ℝ) ^ (-14 : ℤ)) * φ ^ 25 *
            (∑ m ∈ Finset.Ico 12 22, (1 / 2 : ℝ) ^ (2 * (m - 12))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ ((3 : ℝ) * (10 : ℝ) ^ (-14 : ℤ)) * φ ^ 25 * 2 := by
          have hsum_le : (∑ m ∈ Finset.Ico 12 22, (1 / 2 : ℝ) ^ (2 * (m - 12))) ≤ 2 := by
            have hIco : Finset.Ico 12 22 = {12, 13, 14, 15, 16, 17, 18, 19, 20, 21} := by decide
            rw [hIco]; norm_num [Finset.sum_insert, Finset.sum_singleton]
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (6 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) * φ ^ 25 := by ring
  have hs1 := abs_sin_sub_cOffsetSinP (m := 12) (by omega) hφ0.le
  have hs3 := abs_sin_sub_cOffsetSinP (m := 12) (by omega) (by linarith : 0 ≤ 3 * φ)
  have hc1 := abs_cos_sub_cOffsetCosP_succ (m := 11) (by omega) hφ0.le
  have hs2 := abs_sin_sub_cOffsetSinP (m := 12) (by omega) (by linarith : 0 ≤ 2 * φ)
  have htrig_bound : |(N - D * P) - (Np - Dp * P)| ≤ (1 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) * φ ^ 25 := by
    have hrew : (N - D * P) - (Np - Dp * P) =
        (3 / 2 : ℝ) * (Real.sin φ - cOffsetSinP 12 φ) +
        (1 / 6 : ℝ) * (Real.sin (3 * φ) - cOffsetSinP 12 (3 * φ)) -
        2 * φ * (Real.cos φ - cOffsetCosP 12 φ) +
        (Real.sin (2 * φ) - cOffsetSinP 12 (2 * φ)) * P := by
      simp only [N, D, Np, Dp]; ring
    rw [hrew]
    have htri :
        |(3 / 2 : ℝ) * (Real.sin φ - cOffsetSinP 12 φ) +
         (1 / 6 : ℝ) * (Real.sin (3 * φ) - cOffsetSinP 12 (3 * φ)) -
         2 * φ * (Real.cos φ - cOffsetCosP 12 φ) +
         (Real.sin (2 * φ) - cOffsetSinP 12 (2 * φ)) * P| ≤
        (3 / 2 : ℝ) * |Real.sin φ - cOffsetSinP 12 φ| +
        (1 / 6 : ℝ) * |Real.sin (3 * φ) - cOffsetSinP 12 (3 * φ)| +
        2 * φ * |Real.cos φ - cOffsetCosP 12 φ| +
        |Real.sin (2 * φ) - cOffsetSinP 12 (2 * φ)| * |P| := by
      have ha1 := abs_add_le
        ((3 / 2 : ℝ) * (Real.sin φ - cOffsetSinP 12 φ) +
         (1 / 6 : ℝ) * (Real.sin (3 * φ) - cOffsetSinP 12 (3 * φ)) -
         2 * φ * (Real.cos φ - cOffsetCosP 12 φ))
        ((Real.sin (2 * φ) - cOffsetSinP 12 (2 * φ)) * P)
      have ha2 := abs_sub
        ((3 / 2 : ℝ) * (Real.sin φ - cOffsetSinP 12 φ) +
         (1 / 6 : ℝ) * (Real.sin (3 * φ) - cOffsetSinP 12 (3 * φ)))
        (2 * φ * (Real.cos φ - cOffsetCosP 12 φ))
      have ha3 := abs_add_le
        ((3 / 2 : ℝ) * (Real.sin φ - cOffsetSinP 12 φ))
        ((1 / 6 : ℝ) * (Real.sin (3 * φ) - cOffsetSinP 12 (3 * φ)))
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6),
        abs_of_pos (by linarith : (0 : ℝ) < 2 * φ)] at ha1 ha2 ha3
      linarith
    have hconst :
        (3 / 2 : ℝ) / (Nat.factorial 25 : ℝ) +
        (1 / 6 : ℝ) * (3 : ℝ) ^ 25 / (Nat.factorial 25 : ℝ) +
        2 / (Nat.factorial 24 : ℝ) +
        (2 : ℝ) ^ 25 / (Nat.factorial 25 : ℝ) * (1 / 10 : ℝ) ≤
        (1 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) := by
      rw [fact_val_25, fact_val_24]; norm_num
    have ht1 : (3 / 2 : ℝ) * |Real.sin φ - cOffsetSinP 12 φ| ≤
        ((3 / 2 : ℝ) / (Nat.factorial 25 : ℝ)) * φ ^ 25 := by
      calc (3 / 2 : ℝ) * |Real.sin φ - cOffsetSinP 12 φ|
          ≤ (3 / 2 : ℝ) * (φ ^ 25 / (Nat.factorial 25 : ℝ)) := by gcongr
        _ = ((3 / 2 : ℝ) / (Nat.factorial 25 : ℝ)) * φ ^ 25 := by ring
    have ht2 : (1 / 6 : ℝ) * |Real.sin (3 * φ) - cOffsetSinP 12 (3 * φ)| ≤
        ((1 / 6 : ℝ) * (3 : ℝ) ^ 25 / (Nat.factorial 25 : ℝ)) * φ ^ 25 := by
      calc (1 / 6 : ℝ) * |Real.sin (3 * φ) - cOffsetSinP 12 (3 * φ)|
          ≤ (1 / 6 : ℝ) * ((3 * φ) ^ 25 / (Nat.factorial 25 : ℝ)) := by gcongr
        _ = ((1 / 6 : ℝ) * (3 : ℝ) ^ 25 / (Nat.factorial 25 : ℝ)) * φ ^ 25 := by rw [mul_pow]; ring
    have ht3 : 2 * φ * |Real.cos φ - cOffsetCosP 12 φ| ≤
        (2 / (Nat.factorial 24 : ℝ)) * φ ^ 25 := by
      calc 2 * φ * |Real.cos φ - cOffsetCosP 12 φ|
          ≤ 2 * φ * (φ ^ 24 / (Nat.factorial 24 : ℝ)) := by gcongr
        _ = (2 / (Nat.factorial 24 : ℝ)) * φ ^ 25 := by ring
    have ht4 : |Real.sin (2 * φ) - cOffsetSinP 12 (2 * φ)| * |P| ≤
        ((2 : ℝ) ^ 25 / (Nat.factorial 25 : ℝ) * (1 / 10 : ℝ)) * φ ^ 25 := by
      calc |Real.sin (2 * φ) - cOffsetSinP 12 (2 * φ)| * |P|
          ≤ ((2 * φ) ^ 25 / (Nat.factorial 25 : ℝ)) * (1 / 10 : ℝ) := by
            refine mul_le_mul (by simpa using hs2) hP_abs (abs_nonneg _) (by positivity)
        _ = ((2 : ℝ) ^ 25 / (Nat.factorial 25 : ℝ) * (1 / 10 : ℝ)) * φ ^ 25 := by
            rw [mul_pow]; ring
    have hmul_c := mul_le_mul_of_nonneg_right hconst (pow_nonneg hφ0.le 25)
    linarith
  have htot : |N - D * P| ≤ (7 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) * φ ^ 25 := by
    have htri := abs_add_le (Np - Dp * P) ((N - D * P) - (Np - Dp * P))
    have heq : (Np - Dp * P) + ((N - D * P) - (Np - Dp * P)) = N - D * P := by ring
    rw [heq] at htri
    linarith
  rw [hunit_eq, abs_div, abs_of_pos hD_pos]
  calc |N - D * P| / D
      ≤ ((7 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) * φ ^ 25) / (φ ^ 3) :=
        div_le_div₀ (by positivity) htot (by positivity) hD_ge
    _ = (7 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) * φ ^ 22 := by
        field_simp [hφ0.ne']

/-- **Paper Eq. (6) leading two-term expansion** for `0 < φ < 0.5`:
`|e(φ)/r - (φ² / 5 - 13 φ⁴ / 1050)| ≤ φ⁶ / 1000`. -/
theorem centroidOffset_leading_two_terms {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) :
    |centroidOffsetUnit φ - (φ ^ 2 / 5 - 13 * φ ^ 4 / 1050)| ≤ φ ^ 6 / 1000 := by
  have herr := centroidOffsetSeries20_err_le_pow22 hφ0 hφ1
  have hrem1 : (7 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) * φ ^ 22 ≤ φ ^ 6 / 2000 := by
    have hφ16 : φ ^ 16 ≤ 1 := by
      calc φ ^ 16 ≤ (1 / 2 : ℝ) ^ 16 := pow_le_pow_left₀ hφ0.le hφ1.le 16
        _ ≤ 1 := by norm_num
    have hpow : φ ^ 22 = φ ^ 6 * φ ^ 16 := by ring
    rw [hpow]
    have hc : (7 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) ≤ 1 / 2000 := by norm_num
    calc (7 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) * (φ ^ 6 * φ ^ 16)
        ≤ (1 / 2000 : ℝ) * (φ ^ 6 * 1) := by gcongr
      _ = φ ^ 6 / 2000 := by ring
  have hrem2 : |centroidOffsetSeries20 φ - (φ ^ 2 / 5 - 13 * φ ^ 4 / 1050)| ≤ φ ^ 6 / 2000 := by
    rw [centroidOffsetSeries20_eq_sum]
    have hrew : (∑ i ∈ Finset.range 10, pCoeff i * φ ^ (2 * i + 2)) -
        (φ ^ 2 / 5 - 13 * φ ^ 4 / 1050) =
        ∑ i ∈ Finset.Ico 2 10, pCoeff i * φ ^ (2 * i + 2) := by
      have hr : Finset.range 10 = {0, 1} ∪ Finset.Ico 2 10 := by decide
      rw [hr, Finset.sum_union (by decide)]
      norm_num [Finset.sum_insert, Finset.sum_singleton, pCoeff]; ring
    rw [hrew]
    calc |∑ i ∈ Finset.Ico 2 10, pCoeff i * φ ^ (2 * i + 2)|
        ≤ ∑ i ∈ Finset.Ico 2 10, |pCoeff i * φ ^ (2 * i + 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.Ico 2 10, |pCoeff i| * (φ ^ 6 * φ ^ (2 * (i - 2))) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
          rw [abs_mul, abs_of_nonneg (pow_nonneg hφ0.le _)]
          congr 1; rw [← pow_add]; congr 1; omega
      _ ≤ ∑ i ∈ Finset.Ico 2 10, |pCoeff i| * (φ ^ 6 * (1 / 2 : ℝ) ^ (2 * (i - 2))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hφ0.le hφ1.le _) (by positivity))
            (abs_nonneg _)
      _ = φ ^ 6 * (∑ i ∈ Finset.Ico 2 10, |pCoeff i| * (1 / 2 : ℝ) ^ (2 * (i - 2))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ φ ^ 6 * (1 / 2000 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hIco : Finset.Ico 2 10 = {2, 3, 4, 5, 6, 7, 8, 9} := by decide
          rw [hIco]; norm_num [Finset.sum_insert, Finset.sum_singleton, pCoeff]
      _ = φ ^ 6 / 2000 := by ring
  have htri := abs_add_le (centroidOffsetUnit φ - centroidOffsetSeries20 φ)
    (centroidOffsetSeries20 φ - (φ ^ 2 / 5 - 13 * φ ^ 4 / 1050))
  have heq : (centroidOffsetUnit φ - centroidOffsetSeries20 φ) +
      (centroidOffsetSeries20 φ - (φ ^ 2 / 5 - 13 * φ ^ 4 / 1050)) =
      centroidOffsetUnit φ - (φ ^ 2 / 5 - 13 * φ ^ 4 / 1050) := by ring
  rw [heq] at htri
  have hsum : φ ^ 6 / 2000 + φ ^ 6 / 2000 = φ ^ 6 / 1000 := by ring
  calc |centroidOffsetUnit φ - (φ ^ 2 / 5 - 13 * φ ^ 4 / 1050)|
      ≤ |centroidOffsetUnit φ - centroidOffsetSeries20 φ| +
          |centroidOffsetSeries20 φ - (φ ^ 2 / 5 - 13 * φ ^ 4 / 1050)| := htri
    _ ≤ φ ^ 6 / 2000 + φ ^ 6 / 2000 := add_le_add (herr.trans hrem1) hrem2
    _ = φ ^ 6 / 1000 := hsum

/-- **Rigorous remainder bound for the order-`φ²⁰` rational series** (`core.py:_E_SERIES`,
Paper Sect. 2.6, L294–295) when `0 < φ < 0.5`:
`|centroidOffsetUnit φ - centroidOffsetSeries20 φ| < 10⁻¹⁸` (well below double precision). -/
theorem centroidOffsetSeries20_err_lt {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) :
    |centroidOffsetUnit φ - centroidOffsetSeries20 φ| < (10 : ℝ) ^ (-18 : ℤ) := by
  calc |centroidOffsetUnit φ - centroidOffsetSeries20 φ|
      ≤ (7 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) * φ ^ 22 := centroidOffsetSeries20_err_le_pow22 hφ0 hφ1
    _ ≤ (7 : ℝ) * (10 : ℝ) ^ (-14 : ℤ) * (1 / 2 : ℝ) ^ 22 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hφ0.le hφ1.le 22) (by positivity)
    _ < (10 : ℝ) ^ (-18 : ℤ) := by norm_num

/-! ### Full disc centroid and circular arc first-moment line integrals -/

/-- First moment of a closed disc: the centroid of `D.closed` is `D.center` (`core.py:640–641`). -/
theorem firstMoment_closedBall (D : Disk) :
    (∫ z in D.closed, z) = (area D.closed : ℂ) * D.center := by
  set B : Set ℂ := Metric.closedBall (0 : ℂ) D.radius
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hpre : (fun z : ℂ => z + (-D.center)) ⁻¹' B = D.closed := by
    ext z; simp [B, Disk.closed, Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg]
  have hshift : (∫ z in D.closed, z) = ∫ w in B, (w + D.center) := by
    have hD_meas : MeasurableSet D.closed := measurableSet_closedBall
    rw [← integral_indicator hD_meas, ← integral_indicator hB_meas]
    have h := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℂ))
      (fun w : ℂ => B.indicator (fun u => u + D.center) w) (-D.center)
    rw [← h]
    congr 1; ext z
    by_cases hz : z ∈ D.closed
    · have hz' : z + (-D.center) ∈ B := by rwa [← hpre] at hz
      simp [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
    · have hz' : z + (-D.center) ∉ B := by rwa [← hpre] at hz
      simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
  have hint_id : IntegrableOn (fun w : ℂ => w) B volume :=
    continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall 0 D.radius)
  have hint_c : IntegrableOn (fun _ : ℂ => D.center) B volume :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall 0 D.radius)
  have hzero : (∫ w in B, w) = 0 := by
    set I : ℂ := ∫ w in B, w
    have hneg_pre : Neg.neg ⁻¹' B = B := by
      ext w; simp [B, Metric.mem_closedBall, dist_zero_right]
    have hneg : I = -I := by
      change (∫ w in B, w) = -(∫ w in B, w)
      rw [← integral_neg, ← integral_indicator hB_meas, ← integral_indicator hB_meas]
      have h := (Measure.measurePreserving_neg (volume : Measure ℂ)).integral_comp
        (MeasurableEquiv.neg ℂ).measurableEmbedding (B.indicator (fun w : ℂ => w))
      rw [← h]
      congr 1; ext w
      by_cases hw : w ∈ B
      · have hw' : -w ∈ B := by rwa [← hneg_pre] at hw
        simp [Set.indicator_of_mem hw, Set.indicator_of_mem hw']
      · have hw' : -w ∉ B := by rwa [← hneg_pre] at hw
        simp [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
    have h2 : (2 : ℂ) * I = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hvol : volume.real B = area D.closed := by
    have h : volume ((fun z : ℂ => z + (-D.center)) ⁻¹' B) = volume B :=
      measure_preimage_add_right (volume : Measure ℂ) (-D.center) B
    rw [hpre] at h
    simp [area, Measure.real, h]
  rw [hshift, integral_add hint_id hint_c, hzero, zero_add, setIntegral_const, hvol,
    Complex.real_smul]

/-- Segment centroid position in the plane (`core.py:658–659`):
for an arc of circle `D` from `u` to `v` with central angle `Δθ ∈ (0, 2π)` (so `u ≠ v`),
the segment centroid lies at `½(u + v) + e(Δθ/2) * (-i (v - u) / ‖v - u‖)`. -/
def arcSegmentCentroid (D : Disk) (u v : ℂ) (Δθ : ℝ) : ℂ :=
  let chord := v - u
  let e := D.radius * centroidOffsetUnit (Δθ / 2)
  ((u + v) / 2) + (e / ‖chord‖ : ℂ) * (-(Complex.I) * chord)

private lemma circlePt_re_eq (D : Disk) (t : ℝ) :
    (circlePt D t).re = D.center.re + D.radius * Real.cos t := by
  simp [circlePt, Complex.exp_mul_I, mul_comm Complex.I,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]

private lemma circlePt_im_eq (D : Disk) (t : ℝ) :
    (circlePt D t).im = D.center.im + D.radius * Real.sin t := by
  simp [circlePt, Complex.exp_mul_I, mul_comm Complex.I,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]

private lemma hasDerivAt_circlePt_local (D : Disk) (t : ℝ) :
    HasDerivAt (circlePt D)
      ((D.radius : ℂ) * (Complex.I * Complex.exp (Complex.I * (t : ℂ)))) t := by
  unfold circlePt
  have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
  have h2 := h1.cexp
  simpa [mul_comm, mul_left_comm, mul_assoc] using (h2.const_mul (D.radius : ℂ)).const_add D.center

private lemma deriv_circlePt_re (D : Disk) (t : ℝ) :
    (deriv (circlePt D) t).re = -D.radius * Real.sin t := by
  rw [(hasDerivAt_circlePt_local D t).deriv]
  simp [Complex.exp_mul_I, mul_comm Complex.I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

private lemma deriv_circlePt_im (D : Disk) (t : ℝ) :
    (deriv (circlePt D) t).im = D.radius * Real.cos t := by
  rw [(hasDerivAt_circlePt_local D t).deriv]
  simp [Complex.exp_mul_I, mul_comm Complex.I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

private lemma arcSegmentCentroid_circlePt (D : Disk) (α Δθ : ℝ)
    (h0 : 0 < Δθ) (h1 : Δθ < 2 * Real.pi) :
    let m := α + Δθ / 2
    let φ := Δθ / 2
    arcSegmentCentroid D (circlePt D α) (circlePt D (α + Δθ)) Δθ =
      D.center + ((D.radius * (Real.cos φ + centroidOffsetUnit φ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ)) := by
  intro m φ
  have hφ0 : 0 < φ := by dsimp [φ]; linarith
  have hφ1 : φ < Real.pi := by dsimp [φ]; linarith
  have hsin_pos : 0 < Real.sin φ := sin_pos_Ioo_pi hφ0 hφ1
  have hr : 0 < D.radius := D.radius_pos
  set u := circlePt D α
  set v := circlePt D (α + Δθ)
  have hu_re :
      u.re = D.center.re + D.radius * (Real.cos m * Real.cos φ + Real.sin m * Real.sin φ) := by
    have : α = m - φ := by simp [m, φ]
    rw [show u = circlePt D (m - φ) by rw [← this], circlePt_re_eq, Real.cos_sub]
  have hu_im :
      u.im = D.center.im + D.radius * (Real.sin m * Real.cos φ - Real.cos m * Real.sin φ) := by
    have : α = m - φ := by simp [m, φ]
    rw [show u = circlePt D (m - φ) by rw [← this], circlePt_im_eq, Real.sin_sub]
  have hv_re :
      v.re = D.center.re + D.radius * (Real.cos m * Real.cos φ - Real.sin m * Real.sin φ) := by
    have : α + Δθ = m + φ := by simp [m, φ]; ring
    rw [show v = circlePt D (m + φ) by rw [← this], circlePt_re_eq, Real.cos_add]
  have hv_im :
      v.im = D.center.im + D.radius * (Real.sin m * Real.cos φ + Real.cos m * Real.sin φ) := by
    have : α + Δθ = m + φ := by simp [m, φ]; ring
    rw [show v = circlePt D (m + φ) by rw [← this], circlePt_im_eq, Real.sin_add]
  have hchord_re : (v - u).re = -2 * D.radius * Real.sin φ * Real.sin m := by
    simp [hu_re, hv_re]; ring
  have hchord_im : (v - u).im = 2 * D.radius * Real.sin φ * Real.cos m := by
    simp [hu_im, hv_im]; ring
  have hnorm : ‖v - u‖ = 2 * D.radius * Real.sin φ := by
    have hsq : ‖v - u‖ ^ 2 = (2 * D.radius * Real.sin φ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hchord_re, hchord_im]
      have hsc := Real.sin_sq_add_cos_sq m
      nlinarith
    have hnn : 0 ≤ 2 * D.radius * Real.sin φ := by positivity
    nlinarith [norm_nonneg (v - u)]
  have hrew_cent : arcSegmentCentroid D u v Δθ =
      ((u + v) / 2) +
        ((D.radius * centroidOffsetUnit φ / ‖v - u‖ : ℝ) : ℂ) * (-(Complex.I) * (v - u)) := by
    unfold arcSegmentCentroid
    push_cast; rfl
  rw [hrew_cent]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im,
      show Complex.exp (Complex.I * (m : ℂ)) = (Real.cos m : ℂ) + (Real.sin m : ℂ) * Complex.I by
        rw [show Complex.I * (m : ℂ) = (m : ℂ) * Complex.I by ring, Complex.exp_mul_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin]]
    rw [show ((u + v) / 2).re = (u.re + v.re) / 2 by simp, hu_re, hv_re, hchord_im, hnorm]
    field_simp [hr.ne', hsin_pos.ne']
    ring
  · simp only [Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im,
      show Complex.exp (Complex.I * (m : ℂ)) = (Real.cos m : ℂ) + (Real.sin m : ℂ) * Complex.I by
        rw [show Complex.I * (m : ℂ) = (m : ℂ) * Complex.I by ring, Complex.exp_mul_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin]]
    rw [show ((u + v) / 2).im = (u.im + v.im) / 2 by simp, hu_im, hv_im, hchord_re, hnorm]
    field_simp [hr.ne', hsin_pos.ne']
    ring

/-- Green's first x-moment line integral along a circular arc from `u` to `v`:
`½ ∫ (x² dy) = segArea * segCentroid.re + (1/6) (v_y - u_y) (u_x² + u_x v_x + v_x²)`. -/
theorem arc_firstMomentX_integral (D : Disk) (α Δθ : ℝ)
    (h0 : 0 < Δθ) (h1 : Δθ < 2 * Real.pi) :
    let u := circlePt D α
    let v := circlePt D (α + Δθ)
    (1 / 2 : ℝ) * ∫ t in α..(α + Δθ), (circlePt D t).re ^ 2 * (deriv (circlePt D) t).im =
      segArea D.radius Δθ * (arcSegmentCentroid D u v Δθ).re +
        (1 / 6 : ℝ) * (v.im - u.im) * (u.re ^ 2 + u.re * v.re + v.re ^ 2) := by
  intro u v
  set r := D.radius
  set ox := D.center.re
  set m := α + Δθ / 2
  set φ := Δθ / 2
  have hintegrand (t : ℝ) :
      (circlePt D t).re ^ 2 * (deriv (circlePt D) t).im =
        ox ^ 2 * r * Real.cos t + 2 * ox * r ^ 2 * Real.cos t ^ 2 + r ^ 3 * Real.cos t ^ 3 := by
    rw [circlePt_re_eq, deriv_circlePt_im]; ring
  simp_rw [hintegrand]
  set F : ℝ → ℝ := fun t =>
    ox ^ 2 * r * Real.sin t + ox * r ^ 2 * (t + Real.sin t * Real.cos t) +
      r ^ 3 * (Real.sin t - Real.sin t ^ 3 / 3)
  have hF_deriv (t : ℝ) : HasDerivAt F
      (ox ^ 2 * r * Real.cos t + 2 * ox * r ^ 2 * Real.cos t ^ 2 + r ^ 3 * Real.cos t ^ 3) t := by
    have hs := Real.hasDerivAt_sin t
    have hc := Real.hasDerivAt_cos t
    have h1' := hs.const_mul (ox ^ 2 * r)
    have h2' := ((hasDerivAt_id t).add (hs.mul hc)).const_mul (ox * r ^ 2)
    have hs3 : HasDerivAt (fun x : ℝ => Real.sin x ^ 3) (3 * Real.sin t ^ 2 * Real.cos t) t := by
      have h := (hs.mul (hs.mul hs))
      have heq : (fun x : ℝ => Real.sin x ^ 3) =
          fun x : ℝ => Real.sin x * (Real.sin x * Real.sin x) := by
        ext x; ring
      rw [heq]; convert h using 1; simp [Pi.mul_apply]; ring
    have h3' := (hs.sub (hs3.div_const 3)).const_mul (r ^ 3)
    have hcomb := (h1'.add h2').add h3'
    have hsc := Real.sin_sq_add_cos_sq t
    refine hcomb.congr_deriv ?_
    have hsin2 : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith
    ring_nf; rw [hsin2]; ring
  have hint : IntervalIntegrable
      (fun t => ox ^ 2 * r * Real.cos t + 2 * ox * r ^ 2 * Real.cos t ^ 2 +
        r ^ 3 * Real.cos t ^ 3) volume α (α + Δθ) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF_deriv t) hint]
  have hcent := congrArg Complex.re (arcSegmentCentroid_circlePt D α Δθ h0 h1)
  have hexp_re : (Complex.exp (Complex.I * (m : ℂ))).re = Real.cos m := by
    rw [show Complex.I * (m : ℂ) = (m : ℂ) * Complex.I by ring, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hcent
  rw [hexp_re] at hcent
  rw [hcent]
  have hseg_eq : segArea r Δθ * (r * (Real.cos φ + centroidOffsetUnit φ)) =
      (2 / 3 : ℝ) * r ^ 3 * Real.sin φ ^ 3 := by
    have hden : 0 < 2 * φ - Real.sin (2 * φ) := sinDiff_pos (by dsimp [φ]; linarith)
    rw [segArea, centroidOffsetUnit, show Δθ = 2 * φ by dsimp [φ]; ring]
    field_simp [hden.ne']; ring
  have hα : α = m - φ := by simp [m, φ]
  have hβ : α + Δθ = m + φ := by simp [m, φ]; ring
  rw [show u = circlePt D (m - φ) by rw [← hα],
      show v = circlePt D (m + φ) by rw [← hβ],
      show (1 / 2 : ℝ) * (F (α + Δθ) - F α) = (1 / 2 : ℝ) * (F (m + φ) - F (m - φ)) by
        rw [hβ, hα]]
  rw [circlePt_re_eq, circlePt_im_eq, circlePt_re_eq, circlePt_im_eq]
  have hrhs_rew : segArea r Δθ * (ox + r * (Real.cos φ + centroidOffsetUnit φ) * Real.cos m) =
      segArea r Δθ * ox + (segArea r Δθ * (r * (Real.cos φ + centroidOffsetUnit φ))) * Real.cos m :=
    by ring
  rw [hrhs_rew, hseg_eq, segArea, show Δθ = 2 * φ by dsimp [φ]; ring]
  simp only [F, Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub, Real.sin_two_mul]
  have hsm2 : Real.sin m ^ 2 = 1 - Real.cos m ^ 2 := by linarith [Real.sin_sq_add_cos_sq m]
  have hcp2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  ring_nf
  simp only [hsm2, hcp2]
  ring

/-- Green's first y-moment line integral along a circular arc from `u` to `v`:
`-½ ∫ (y² dx) = segArea * segCentroid.im - (1/6) (v_x - u_x) (u_y² + u_y v_y + v_y²)`. -/
theorem arc_firstMomentY_integral (D : Disk) (α Δθ : ℝ)
    (h0 : 0 < Δθ) (h1 : Δθ < 2 * Real.pi) :
    let u := circlePt D α
    let v := circlePt D (α + Δθ)
    (-(1 / 2 : ℝ)) * ∫ t in α..(α + Δθ), (circlePt D t).im ^ 2 * (deriv (circlePt D) t).re =
      segArea D.radius Δθ * (arcSegmentCentroid D u v Δθ).im -
        (1 / 6 : ℝ) * (v.re - u.re) * (u.im ^ 2 + u.im * v.im + v.im ^ 2) := by
  intro u v
  set r := D.radius
  set oy := D.center.im
  set m := α + Δθ / 2
  set φ := Δθ / 2
  have hintegrand (t : ℝ) :
      (circlePt D t).im ^ 2 * (deriv (circlePt D) t).re =
        -oy ^ 2 * r * Real.sin t - 2 * oy * r ^ 2 * Real.sin t ^ 2 - r ^ 3 * Real.sin t ^ 3 := by
    rw [circlePt_im_eq, deriv_circlePt_re]; ring
  simp_rw [hintegrand]
  set G : ℝ → ℝ := fun t =>
    oy ^ 2 * r * Real.cos t - oy * r ^ 2 * (t - Real.sin t * Real.cos t) +
      r ^ 3 * (Real.cos t - Real.cos t ^ 3 / 3)
  have hG_deriv (t : ℝ) : HasDerivAt G
      (-oy ^ 2 * r * Real.sin t - 2 * oy * r ^ 2 * Real.sin t ^ 2 - r ^ 3 * Real.sin t ^ 3) t := by
    have hs := Real.hasDerivAt_sin t
    have hc := Real.hasDerivAt_cos t
    have h1' := hc.const_mul (oy ^ 2 * r)
    have h2' := ((hasDerivAt_id t).sub (hs.mul hc)).const_mul (oy * r ^ 2)
    have hc3 : HasDerivAt (fun x : ℝ => Real.cos x ^ 3) (-3 * Real.cos t ^ 2 * Real.sin t) t := by
      have h := (hc.mul (hc.mul hc))
      have heq : (fun x : ℝ => Real.cos x ^ 3) =
          fun x : ℝ => Real.cos x * (Real.cos x * Real.cos x) := by
        ext x; ring
      rw [heq]; convert h using 1; simp [Pi.mul_apply]; ring
    have h3' := (hc.sub (hc3.div_const 3)).const_mul (r ^ 3)
    have hcomb := (h1'.sub h2').add h3'
    have hsc := Real.sin_sq_add_cos_sq t
    refine hcomb.congr_deriv ?_
    have hcos2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith
    ring_nf; rw [hcos2]; ring
  have hint : IntervalIntegrable
      (fun t => -oy ^ 2 * r * Real.sin t - 2 * oy * r ^ 2 * Real.sin t ^ 2 -
        r ^ 3 * Real.sin t ^ 3) volume α (α + Δθ) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG_deriv t) hint]
  have hcent := congrArg Complex.im (arcSegmentCentroid_circlePt D α Δθ h0 h1)
  have hexp_im : (Complex.exp (Complex.I * (m : ℂ))).im = Real.sin m := by
    rw [show Complex.I * (m : ℂ) = (m : ℂ) * Complex.I by ring, Complex.exp_mul_I]
    simp [Complex.sin_ofReal_re]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at hcent
  rw [hexp_im] at hcent
  rw [hcent]
  have hseg_eq : segArea r Δθ * (r * (Real.cos φ + centroidOffsetUnit φ)) =
      (2 / 3 : ℝ) * r ^ 3 * Real.sin φ ^ 3 := by
    have hden : 0 < 2 * φ - Real.sin (2 * φ) := sinDiff_pos (by dsimp [φ]; linarith)
    rw [segArea, centroidOffsetUnit, show Δθ = 2 * φ by dsimp [φ]; ring]
    field_simp [hden.ne']; ring
  have hα : α = m - φ := by simp [m, φ]
  have hβ : α + Δθ = m + φ := by simp [m, φ]; ring
  rw [show u = circlePt D (m - φ) by rw [← hα],
      show v = circlePt D (m + φ) by rw [← hβ],
      show -(1 / 2 : ℝ) * (G (α + Δθ) - G α) = -(1 / 2 : ℝ) * (G (m + φ) - G (m - φ)) by
        rw [hβ, hα]]
  rw [circlePt_re_eq, circlePt_im_eq, circlePt_re_eq, circlePt_im_eq]
  have hrhs_rew : segArea r Δθ * (oy + r * (Real.cos φ + centroidOffsetUnit φ) * Real.sin m) =
      segArea r Δθ * oy + (segArea r Δθ * (r * (Real.cos φ + centroidOffsetUnit φ))) * Real.sin m :=
    by ring
  rw [hrhs_rew, hseg_eq, segArea, show Δθ = 2 * φ by dsimp [φ]; ring]
  simp only [G, Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub, Real.sin_two_mul]
  have hcm2 : Real.cos m ^ 2 = 1 - Real.sin m ^ 2 := by linarith [Real.sin_sq_add_cos_sq m]
  have hcp2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  ring_nf
  simp only [hcm2, hcp2]
  ring

/-! ### Composite boundary cycle first-moment decomposition -/

private lemma arc_eval_eq_circlePt {D : Fin 3 → Disk} (A : BoundaryArc D) :
    ∃ α : ℝ, (∀ s : ℝ, A.eval s = circlePt (D A.idx) (α + s * A.angle)) ∧
      A.startPt = circlePt (D A.idx) α ∧ A.endPt = circlePt (D A.idx) (α + A.angle) := by
  set d := D A.idx
  set w := A.startPt - d.center
  set α := w.arg
  have hw_norm : ‖w‖ = d.radius := by
    have h := A.start_on
    simpa [Disk.circle, Metric.mem_sphere, dist_eq_norm, w] using h
  have hw_eq : w = (d.radius : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := by
    rw [← hw_norm, show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring]
    exact (Complex.norm_mul_exp_arg_mul_I w).symm
  refine ⟨α, ?_, ?_, ?_⟩
  · intro s
    unfold BoundaryArc.eval circlePt
    calc d.center + w * Complex.exp (Complex.I * ((s * A.angle : ℝ) : ℂ))
        = d.center + ((d.radius : ℂ) * Complex.exp (Complex.I * (α : ℂ))) *
            Complex.exp (Complex.I * ((s * A.angle : ℝ) : ℂ)) := by rw [hw_eq]
      _ = d.center + (d.radius : ℂ) * Complex.exp (Complex.I * ((α + s * A.angle : ℝ) : ℂ)) :=
          by rw [mul_assoc, ← Complex.exp_add]; congr 3; push_cast; ring
  · unfold circlePt
    calc A.startPt = d.center + w := by simp [w]
      _ = d.center + (d.radius : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := by rw [hw_eq]
  · unfold circlePt
    calc A.endPt = d.center + w * Complex.exp (Complex.I * (A.angle : ℂ)) := A.end_eq
      _ = d.center + ((d.radius : ℂ) * Complex.exp (Complex.I * (α : ℂ))) *
            Complex.exp (Complex.I * (A.angle : ℂ)) := by rw [hw_eq]
      _ = d.center + (d.radius : ℂ) * Complex.exp (Complex.I * ((α + A.angle : ℝ) : ℂ)) :=
          by rw [mul_assoc, ← Complex.exp_add]; congr 3; push_cast; ring

private lemma cycle_sum_telescope {D : Fin 3 → Disk} {n : ℕ} (C : BoundaryCycle D n) (f : ℂ → ℝ) :
    (∑ i : Fin n, (f (C.arcs i).endPt - f (C.arcs i).startPt)) = 0 := by
  let σ : Fin n → Fin n := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ C.hn⟩
  have hbij : Function.Bijective σ := by
    refine Finite.injective_iff_bijective.mp fun i j h => ?_
    have heq : (i.val + 1) % n = (j.val + 1) % n := congrArg Fin.val h
    apply Fin.ext
    by_cases hi : i.val + 1 < n <;> by_cases hj : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at heq; omega
    · have hj' : j.val + 1 = n := by omega
      rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at heq; omega
    · have hi' : i.val + 1 = n := by omega
      rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at heq; omega
    · omega
  rw [Finset.sum_sub_distrib]
  have hsum : (∑ i : Fin n, f (C.arcs i).endPt) = ∑ i : Fin n, f (C.arcs i).startPt := by
    calc (∑ i : Fin n, f (C.arcs i).endPt)
        = ∑ i : Fin n, f (C.arcs (σ i)).startPt :=
          Finset.sum_congr rfl fun i _ => congrArg f (C.closed i)
      _ = ∑ i : Fin n, f (C.arcs i).startPt :=
          Equiv.sum_comp (Equiv.ofBijective σ hbij) (fun i => f (C.arcs i).startPt)
  linarith

private lemma arcSegmentCentroid_translate (D : Disk) (u v p : ℂ) (Δθ : ℝ) :
    arcSegmentCentroid (D.translate (-p)) (u - p) (v - p) Δθ =
      arcSegmentCentroid D u v Δθ - p := by
  unfold arcSegmentCentroid Disk.translate
  have hch : v - p - (u - p) = v - u := by ring
  rw [hch]; ring

/-- **Composite centroid moment identity** (`core.py:631–664`, Paper Sect. 2.6, L295–297):
for any closed boundary cycle `C` whose arcs have `Δθ < 2π` (i.e. `u ≠ v`), the Green's-theorem
first-moment circulation `½ ∮ x² dy` (and `-½ ∮ y² dx`) relative to basepoint `p` equals the
triangle-fan polygon moment plus the sum of `segArea * (arcSegmentCentroid - p)`. -/
theorem cycle_firstMoment_decomp {D : Fin 3 → Disk} {n : ℕ} (C : BoundaryCycle D n) (p : ℂ)
    (hlt : ∀ i : Fin n, (C.arcs i).angle < 2 * Real.pi) :
    (∑ i : Fin n,
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
          (((C.arcs i).eval s - p).re) ^ 2 * (deriv (C.arcs i).eval s).im) =
      (∑ i : Fin n,
        segArea (D (C.arcs i).idx).radius (C.arcs i).angle *
          (arcSegmentCentroid (D (C.arcs i).idx) (C.arcs i).startPt (C.arcs i).endPt
            (C.arcs i).angle - p).re) +
      (∑ i : Fin n,
        cross ((C.arcs i).startPt - p) ((C.arcs i).endPt - p) / 2 *
          (((C.arcs i).startPt - p).re + ((C.arcs i).endPt - p).re) / 3) ∧
    (∑ i : Fin n,
        -(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
          (((C.arcs i).eval s - p).im) ^ 2 * (deriv (C.arcs i).eval s).re) =
      (∑ i : Fin n,
        segArea (D (C.arcs i).idx).radius (C.arcs i).angle *
          (arcSegmentCentroid (D (C.arcs i).idx) (C.arcs i).startPt (C.arcs i).endPt
            (C.arcs i).angle - p).im) +
      (∑ i : Fin n,
        cross ((C.arcs i).startPt - p) ((C.arcs i).endPt - p) / 2 *
          (((C.arcs i).startPt - p).im + ((C.arcs i).endPt - p).im) / 3) := by
  constructor
  · have hterm (i : Fin n) :
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
          (((C.arcs i).eval s - p).re) ^ 2 * (deriv (C.arcs i).eval s).im =
        segArea (D (C.arcs i).idx).radius (C.arcs i).angle *
          (arcSegmentCentroid (D (C.arcs i).idx) (C.arcs i).startPt (C.arcs i).endPt
            (C.arcs i).angle - p).re +
        cross ((C.arcs i).startPt - p) ((C.arcs i).endPt - p) / 2 *
          (((C.arcs i).startPt - p).re + ((C.arcs i).endPt - p).re) / 3 +
        (1 / 6 : ℝ) * ((((C.arcs i).endPt).re - p.re) ^ 2 * (((C.arcs i).endPt).im - p.im) -
          (((C.arcs i).startPt).re - p.re) ^ 2 * (((C.arcs i).startPt).im - p.im)) := by
      set A := C.arcs i
      set d := (D A.idx).translate (-p)
      obtain ⟨α, heval, hst, hen⟩ := arc_eval_eq_circlePt A
      have hsub_pt (t : ℝ) : circlePt (D A.idx) t - p = circlePt d t := by
        simp [circlePt, d, Disk.translate]; ring
      have hderiv_s (s : ℝ) :
          deriv A.eval s = (A.angle : ℂ) * deriv (circlePt d) (α + s * A.angle) := by
        have hf : A.eval = fun x => circlePt d (α + x * A.angle) + p := by
          ext x; rw [heval, ← hsub_pt]; ring
        rw [hf]
        have hlin : HasDerivAt (fun x : ℝ => α + x * A.angle) A.angle s := by
          simpa using ((hasDerivAt_id s).mul_const A.angle).const_add α
        have hcomp := (hasDerivAt_circlePt_local d (α + s * A.angle)).scomp s hlin
        have hadd : HasDerivAt (fun x : ℝ => circlePt d (α + x * A.angle) + p) _ s :=
          hcomp.add_const p
        rw [hadd.deriv, (hasDerivAt_circlePt_local d (α + s * A.angle)).deriv, Complex.real_smul]
      have hsubst :
          (∫ s in (0 : ℝ)..1,
            ((A.eval s - p).re) ^ 2 * (deriv A.eval s).im) =
          ∫ t in α..(α + A.angle),
            (circlePt d t).re ^ 2 * (deriv (circlePt d) t).im := by
        have hrew (s : ℝ) :
            ((A.eval s - p).re) ^ 2 * (deriv A.eval s).im =
            A.angle * ((circlePt d (α + s * A.angle)).re ^ 2 *
              (deriv (circlePt d) (α + s * A.angle)).im) := by
          rw [heval, hsub_pt, hderiv_s]
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          ring
        simp_rw [hrew]
        rw [intervalIntegral.integral_const_mul]
        have hadd := intervalIntegral.integral_comp_add_left
          (f := fun t => (circlePt d t).re ^ 2 * (deriv (circlePt d) t).im)
          (a := 0) (b := A.angle) α
        simp only [add_zero] at hadd
        have hlin_sub :
            A.angle * (∫ s in (0 : ℝ)..1,
              (circlePt d (α + s * A.angle)).re ^ 2 *
              (deriv (circlePt d) (α + s * A.angle)).im) =
            ∫ u in (0 : ℝ)..A.angle,
              (circlePt d (α + u)).re ^ 2 * (deriv (circlePt d) (α + u)).im := by
          have := intervalIntegral.integral_comp_mul_right
            (f := fun u => (circlePt d (α + u)).re ^ 2 * (deriv (circlePt d) (α + u)).im)
            (a := 0) (b := 1) A.angle_pos.ne'
          simp only [zero_mul, one_mul, smul_eq_mul] at this
          rw [this, mul_inv_cancel_left₀ A.angle_pos.ne']
        rw [hlin_sub, hadd]
      rw [hsubst, arc_firstMomentX_integral d α A.angle A.angle_pos (hlt i)]
      have hst' : circlePt d α = A.startPt - p := by rw [← hsub_pt, ← hst]
      have hen' : circlePt d (α + A.angle) = A.endPt - p := by rw [← hsub_pt, ← hen]
      rw [hst', hen', arcSegmentCentroid_translate]
      simp only [d, Disk.translate, cross, Complex.sub_re, Complex.sub_im]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have htele := cycle_sum_telescope C (fun z => (z.re - p.re) ^ 2 * (z.im - p.im))
    rw [← Finset.mul_sum, htele, mul_zero, add_zero]
  · have hterm (i : Fin n) :
        -(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
          (((C.arcs i).eval s - p).im) ^ 2 * (deriv (C.arcs i).eval s).re =
        segArea (D (C.arcs i).idx).radius (C.arcs i).angle *
          (arcSegmentCentroid (D (C.arcs i).idx) (C.arcs i).startPt (C.arcs i).endPt
            (C.arcs i).angle - p).im +
        cross ((C.arcs i).startPt - p) ((C.arcs i).endPt - p) / 2 *
          (((C.arcs i).startPt - p).im + ((C.arcs i).endPt - p).im) / 3 -
        (1 / 6 : ℝ) * ((((C.arcs i).endPt).re - p.re) * (((C.arcs i).endPt).im - p.im) ^ 2 -
          (((C.arcs i).startPt).re - p.re) * (((C.arcs i).startPt).im - p.im) ^ 2) := by
      set A := C.arcs i
      set d := (D A.idx).translate (-p)
      obtain ⟨α, heval, hst, hen⟩ := arc_eval_eq_circlePt A
      have hsub_pt (t : ℝ) : circlePt (D A.idx) t - p = circlePt d t := by
        simp [circlePt, d, Disk.translate]; ring
      have hderiv_s (s : ℝ) :
          deriv A.eval s = (A.angle : ℂ) * deriv (circlePt d) (α + s * A.angle) := by
        have hf : A.eval = fun x => circlePt d (α + x * A.angle) + p := by
          ext x; rw [heval, ← hsub_pt]; ring
        rw [hf]
        have hlin : HasDerivAt (fun x : ℝ => α + x * A.angle) A.angle s := by
          simpa using ((hasDerivAt_id s).mul_const A.angle).const_add α
        have hcomp := (hasDerivAt_circlePt_local d (α + s * A.angle)).scomp s hlin
        have hadd : HasDerivAt (fun x : ℝ => circlePt d (α + x * A.angle) + p) _ s :=
          hcomp.add_const p
        rw [hadd.deriv, (hasDerivAt_circlePt_local d (α + s * A.angle)).deriv, Complex.real_smul]
      have hsubst :
          (∫ s in (0 : ℝ)..1,
            ((A.eval s - p).im) ^ 2 * (deriv A.eval s).re) =
          ∫ t in α..(α + A.angle),
            (circlePt d t).im ^ 2 * (deriv (circlePt d) t).re := by
        have hrew (s : ℝ) :
            ((A.eval s - p).im) ^ 2 * (deriv A.eval s).re =
            A.angle * ((circlePt d (α + s * A.angle)).im ^ 2 *
              (deriv (circlePt d) (α + s * A.angle)).re) := by
          rw [heval, hsub_pt, hderiv_s]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          ring
        simp_rw [hrew]
        rw [intervalIntegral.integral_const_mul]
        have hadd := intervalIntegral.integral_comp_add_left
          (f := fun t => (circlePt d t).im ^ 2 * (deriv (circlePt d) t).re)
          (a := 0) (b := A.angle) α
        simp only [add_zero] at hadd
        have hlin_sub :
            A.angle * (∫ s in (0 : ℝ)..1,
              (circlePt d (α + s * A.angle)).im ^ 2 *
              (deriv (circlePt d) (α + s * A.angle)).re) =
            ∫ u in (0 : ℝ)..A.angle,
              (circlePt d (α + u)).im ^ 2 * (deriv (circlePt d) (α + u)).re := by
          have := intervalIntegral.integral_comp_mul_right
            (f := fun u => (circlePt d (α + u)).im ^ 2 * (deriv (circlePt d) (α + u)).re)
            (a := 0) (b := 1) A.angle_pos.ne'
          simp only [zero_mul, one_mul, smul_eq_mul] at this
          rw [this, mul_inv_cancel_left₀ A.angle_pos.ne']
        rw [hlin_sub, hadd]
      rw [hsubst, arc_firstMomentY_integral d α A.angle A.angle_pos (hlt i)]
      have hst' : circlePt d α = A.startPt - p := by rw [← hsub_pt, ← hst]
      have hen' : circlePt d (α + A.angle) = A.endPt - p := by rw [← hsub_pt, ← hen]
      rw [hst', hen', arcSegmentCentroid_translate]
      simp only [d, Disk.translate, cross, Complex.sub_re, Complex.sub_im]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have htele := cycle_sum_telescope C (fun z => (z.re - p.re) * (z.im - p.im) ^ 2)
    rw [← Finset.mul_sum, htele, mul_zero, sub_zero]

end Reuleaux
