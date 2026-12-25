import Reuleaux.Defs
import Reuleaux.Prelim
import Reuleaux.Crossings
import Reuleaux.ArcGeometry
import Reuleaux.ChordIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Two-Disc Lens Area and the Reflex-Arc Segment Error (Fewell / Kipping vs. Gordon & Agol)

Proves Items 3 and 4:
* Exact area of a two-disc overlap `D₁ ∩ D₂` via the stable `2 atan2(h, aᵢ)` two-segment formula
  (Paper Sect. 2.4, L268–270; `core.py:lens_area`, L159–170).
* Exact equivalence with the textbook `arccos` lens formula (Paper Eq. (1), L109–116) for all
  crossing pairs `|r₁ - r₂| < d < r₁ + r₂`.
* Exact chord-based identities for minor (`Δθ ≤ π`) and major/reflex (`Δθ > π`, Gordon & Agol 2022
  App. B) circular segments, plus proof that Fewell (2006) Eq. (16) / Kipping (2011) Eq. (37) is
  continuous at `Δθ = π` and strictly underestimates reflex segments by `r² (Δθ - π)`
  (Paper Sect. 1, L75–86; Sect. 3.2, L379–388).
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace Reuleaux

/-- Stable two-disc lens area formula (`core.py:lens_area`, Paper Sect. 2.4, L268–270). -/
def lensAreaStable (r₁ r₂ d : ℝ) : ℝ :=
  if d ≥ r₁ + r₂ then 0
  else if d ≤ |r₁ - r₂| then Real.pi * (min r₁ r₂) ^ 2
  else
    let h := Real.sqrt (halfChordSq r₁ r₂ d)
    let a₁ := radicalDist r₁ r₂ d
    let a₂ := radicalDist r₂ r₁ d
    segArea r₁ (2 * atan2 h a₁) + segArea r₂ (2 * atan2 h a₂)

/-- Textbook two-disc lens formula (Paper Eq. (1), L109–116). -/
def lensAreaTextbook (r₁ r₂ d : ℝ) : ℝ :=
  r₁ ^ 2 * Real.arccos ((d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d * r₁)) +
    r₂ ^ 2 * Real.arccos ((d ^ 2 + r₂ ^ 2 - r₁ ^ 2) / (2 * d * r₂)) -
    (1 / 2) * Real.sqrt (heronProd r₁ r₂ d)

/-- Minor circular segment area on chord `c` of radius `r`:
`r² arcsin(c / (2r)) - (c / 4) √(4r² - c²)`. -/
def minorSegChord (r c : ℝ) : ℝ :=
  r ^ 2 * Real.arcsin (c / (2 * r)) - c / 4 * Real.sqrt (4 * r ^ 2 - c ^ 2)

/-- Gordon & Agol (2022, App. B) corrected major/reflex segment area on chord `c`:
`r² (π - arcsin(c / (2r))) + (c / 4) √(4r² - c²)` (Paper Sect. 1, L82–83). -/
def majorSegGordonAgol (r c : ℝ) : ℝ :=
  r ^ 2 * (Real.pi - Real.arcsin (c / (2 * r))) + c / 4 * Real.sqrt (4 * r ^ 2 - c ^ 2)

/-- Historical Fewell (2006) Eq. (16) / Kipping (2011) Eq. (37) reflex formula (missing `π r²`
and using `+arcsin` instead of `π - arcsin`; Paper Sect. 1, L76–80). -/
def majorSegFewellWrong (r c : ℝ) : ℝ :=
  r ^ 2 * Real.arcsin (c / (2 * r)) + c / 4 * Real.sqrt (4 * r ^ 2 - c ^ 2)

/-! ### Private helpers for segment area and rigid-motion invariance -/

private lemma norm_sq_eq_re_sq_add_im_sq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma lens_norm_sq_sub (c : ℝ) (u : ℂ) :
    ‖u - (c : ℂ)‖ ^ 2 = (u.re - c) ^ 2 + u.im ^ 2 := by
  rw [norm_sq_eq_re_sq_add_im_sq]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]

private lemma lens_mem_closedBall {c r : ℝ} (hr : 0 ≤ r) (u : ℂ) :
    u ∈ Metric.closedBall (c : ℂ) r ↔ (u.re - c) ^ 2 + u.im ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, dist_eq_norm, ← lens_norm_sq_sub]
  constructor
  · intro h; nlinarith [norm_nonneg (u - (c : ℂ))]
  · intro h; nlinarith [norm_nonneg (u - (c : ℂ))]

private lemma lens_slice_vol (c r x : ℝ) :
    volume {y : ℝ | (x - c) ^ 2 + y ^ 2 ≤ r ^ 2} =
      ENNReal.ofReal (2 * Real.sqrt (r ^ 2 - (x - c) ^ 2)) := by
  by_cases h : (x - c) ^ 2 ≤ r ^ 2
  · have hq : 0 ≤ r ^ 2 - (x - c) ^ 2 := by linarith
    have hs0 := Real.sqrt_nonneg (r ^ 2 - (x - c) ^ 2)
    have hsq := Real.sq_sqrt hq
    have hset : {y : ℝ | (x - c) ^ 2 + y ^ 2 ≤ r ^ 2} =
        Icc (-Real.sqrt (r ^ 2 - (x - c) ^ 2)) (Real.sqrt (r ^ 2 - (x - c) ^ 2)) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · intro hy
        exact abs_le.mp (Real.abs_le_sqrt (by linarith : y ^ 2 ≤ r ^ 2 - (x - c) ^ 2))
      · rintro ⟨h1, h2⟩; nlinarith
    rw [hset, Real.volume_Icc]
    congr 1; ring
  · have h' : r ^ 2 < (x - c) ^ 2 := not_le.mp h
    have hq : r ^ 2 - (x - c) ^ 2 ≤ 0 := by linarith
    have hset : {y : ℝ | (x - c) ^ 2 + y ^ 2 ≤ r ^ 2} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      nlinarith [sq_nonneg y]
    rw [hset, measure_empty, Real.sqrt_eq_zero'.mpr hq, mul_zero, ENNReal.ofReal_zero]

private lemma lens_T_measurable (c r : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet {p : ℝ × ℝ | (p.1 - c) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1 ∈ A} :=
  (measurableSet_le (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1 - c) ^ 2 + p.2 ^ 2)
    measurable_const).inter (measurable_fst hA)

private lemma lens_region_integral (c r : ℝ) {A : Set ℝ} (hA : MeasurableSet A)
    (hAb : A ⊆ Icc (c - r) (c + r)) :
    volume.real {p : ℝ × ℝ | (p.1 - c) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1 ∈ A} =
      ∫ x in A, 2 * Real.sqrt (r ^ 2 - (x - c) ^ 2) := by
  have hcont : Continuous fun x : ℝ => 2 * Real.sqrt (r ^ 2 - (x - c) ^ 2) := by fun_prop
  have hint : IntegrableOn (fun x : ℝ => 2 * Real.sqrt (r ^ 2 - (x - c) ^ 2)) A :=
    hcont.integrableOn_Icc.mono_set hAb
  have hnn : 0 ≤ᵐ[volume.restrict A] fun x : ℝ => 2 * Real.sqrt (r ^ 2 - (x - c) ^ 2) :=
    ae_of_all _ fun _ => by positivity
  have hT := lens_T_measurable c r hA
  have hfib : ∀ x : ℝ,
      volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | (p.1 - c) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1 ∈ A}) =
        A.indicator (fun x => ENNReal.ofReal (2 * Real.sqrt (r ^ 2 - (x - c) ^ 2))) x := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | (p.1 - c) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1 ∈ A} =
          {y : ℝ | (x - c) ^ 2 + y ^ 2 ≤ r ^ 2} := by ext y; simp [hx]
      rw [hpre, lens_slice_vol]
    · rw [Set.indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | (p.1 - c) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1 ∈ A} = ∅ := by
        ext y; simp [hx]
      rw [hpre, measure_empty]
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_apply hT, lintegral_congr hfib,
    lintegral_indicator hA, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]

private lemma lens_ftc (c r a b : ℝ) (hr : 0 < r) (hab : a ≤ b)
    (ha : c - r ≤ a) (hb : b ≤ c + r) :
    ∫ x in a..b, 2 * Real.sqrt (r ^ 2 - (x - c) ^ 2) =
      ((b - c) * Real.sqrt (r ^ 2 - (b - c) ^ 2) + r ^ 2 * Real.arcsin ((b - c) / r)) -
        ((a - c) * Real.sqrt (r ^ 2 - (a - c) ^ 2) + r ^ 2 * Real.arcsin ((a - c) / r)) := by
  have hr' : r ≠ 0 := hr.ne'
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
  · exact (by fun_prop : Continuous fun x : ℝ =>
      (x - c) * Real.sqrt (r ^ 2 - (x - c) ^ 2) +
        r ^ 2 * Real.arcsin ((x - c) / r)).continuousOn
  · intro x hx
    have hx1 : -r < x - c := by linarith [hx.1]
    have hx2 : x - c < r := by linarith [hx.2]
    have hq : 0 < r ^ 2 - (x - c) ^ 2 := by nlinarith
    have hw0 : 0 < Real.sqrt (r ^ 2 - (x - c) ^ 2) := Real.sqrt_pos.mpr hq
    have hwsq : Real.sqrt (r ^ 2 - (x - c) ^ 2) ^ 2 = r ^ 2 - (x - c) ^ 2 :=
      Real.sq_sqrt hq.le
    set w := Real.sqrt (r ^ 2 - (x - c) ^ 2)
    have hw' : w ≠ 0 := hw0.ne'
    have hu : (x - c) / r ∈ Ioo (-1 : ℝ) 1 :=
      ⟨(lt_div_iff₀ hr).mpr (by linarith), (div_lt_iff₀ hr).mpr (by linarith)⟩
    have h1 : HasDerivAt (fun y : ℝ => y - c) 1 x := (hasDerivAt_id x).sub_const c
    have h2 : HasDerivAt (fun y : ℝ => r ^ 2 - (y - c) ^ 2) (-(2 * (x - c))) x := by
      convert (h1.pow 2).const_sub (r ^ 2) using 1; simp
    have h3 : HasDerivAt (fun y : ℝ => Real.sqrt (r ^ 2 - (y - c) ^ 2))
        (-(2 * (x - c)) / (2 * w)) x := h2.sqrt hq.ne'
    have h4 : HasDerivAt (fun y : ℝ => (y - c) * Real.sqrt (r ^ 2 - (y - c) ^ 2))
        (1 * w + (x - c) * (-(2 * (x - c)) / (2 * w))) x := h1.mul h3
    have h5 : HasDerivAt (fun y : ℝ => Real.arcsin ((y - c) / r))
        (1 / Real.sqrt (1 - ((x - c) / r) ^ 2) * (1 / r)) x :=
      HasDerivAt.comp x (h₂ := Real.arcsin) (Real.hasDerivAt_arcsin hu.1.ne' hu.2.ne)
        (h1.div_const r)
    have hsqrt1 : Real.sqrt (1 - ((x - c) / r) ^ 2) = w / r := by
      have e : 1 - ((x - c) / r) ^ 2 = (w / r) ^ 2 := by
        rw [div_pow w r 2, hwsq]; field_simp
      rw [e, Real.sqrt_sq (div_nonneg hw0.le hr.le)]
    have e1 : r ^ 2 * (1 / (w / r) * (1 / r)) = r ^ 2 / w := by field_simp
    have e2 : (x - c) * (-(2 * (x - c)) / (2 * w)) = -((x - c) ^ 2 / w) := by field_simp
    have e3 : r ^ 2 / w - (x - c) ^ 2 / w = w := by
      rw [← sub_div, ← hwsq, pow_two, mul_div_assoc, div_self hw', mul_one]
    have key : 2 * w = (1 * w + (x - c) * (-(2 * (x - c)) / (2 * w))) +
        r ^ 2 * (1 / Real.sqrt (1 - ((x - c) / r) ^ 2) * (1 / r)) := by
      rw [hsqrt1, e1, e2]; linarith [e3]
    exact (h4.add (h5.const_mul (r ^ 2))).congr_deriv key.symm
  · exact (by fun_prop : Continuous fun x : ℝ =>
      2 * Real.sqrt (r ^ 2 - (x - c) ^ 2)).intervalIntegrable _ _

private lemma area_segment_right (c : ℝ) {r s : ℝ} (hr : 0 < r) (hs : |s| ≤ r) :
    area {u : ℂ | u ∈ Metric.closedBall (c : ℂ) r ∧ c + s < u.re} =
      r ^ 2 * Real.arccos (s / r) - s * Real.sqrt (r ^ 2 - s ^ 2) := by
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hset : {u : ℂ | u ∈ Metric.closedBall (c : ℂ) r ∧ c + s < u.re} =
      Complex.measurableEquivRealProd ⁻¹'
        {p : ℝ × ℝ | (p.1 - c) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1 ∈ Ioc (c + s) (c + r)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Complex.measurableEquivRealProd_apply,
      Set.mem_Ioc]
    rw [lens_mem_closedBall hr.le]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, by nlinarith [sq_nonneg u.im]⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
  have hAb : Ioc (c + s) (c + r) ⊆ Icc (c - r) (c + r) :=
    fun _ hx => ⟨by linarith [hx.1], hx.2⟩
  have hT := lens_T_measurable c r (measurableSet_Ioc (a := c + s) (b := c + r))
  rw [area, hset, measureReal_def, Complex.volume_preserving_equiv_real_prod.measure_preimage
    hT.nullMeasurableSet, ← measureReal_def, lens_region_integral c r measurableSet_Ioc hAb,
    ← intervalIntegral.integral_of_le (by linarith : c + s ≤ c + r),
    lens_ftc c r (c + s) (c + r) hr (by linarith) (by linarith) le_rfl]
  have e1 : c + r - c = r := by ring
  have e2 : c + s - c = s := by ring
  rw [e1, e2, sub_self, Real.sqrt_zero, mul_zero, zero_add, div_self hr.ne', Real.arcsin_one,
    Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

private lemma area_segment_left (c : ℝ) {r s : ℝ} (hr : 0 < r) (hs : |s| ≤ r) :
    area {u : ℂ | u ∈ Metric.closedBall (c : ℂ) r ∧ u.re ≤ c - s} =
      r ^ 2 * Real.arccos (s / r) - s * Real.sqrt (r ^ 2 - s ^ 2) := by
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hset : {u : ℂ | u ∈ Metric.closedBall (c : ℂ) r ∧ u.re ≤ c - s} =
      Complex.measurableEquivRealProd ⁻¹'
        {p : ℝ × ℝ | (p.1 - c) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1 ∈ Icc (c - r) (c - s)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Complex.measurableEquivRealProd_apply,
      Set.mem_Icc]
    rw [lens_mem_closedBall hr.le]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by nlinarith [sq_nonneg u.im], h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
  have hAb : Icc (c - r) (c - s) ⊆ Icc (c - r) (c + r) := Icc_subset_Icc le_rfl (by linarith)
  have hT := lens_T_measurable c r (measurableSet_Icc (a := c - r) (b := c - s))
  rw [area, hset, measureReal_def, Complex.volume_preserving_equiv_real_prod.measure_preimage
    hT.nullMeasurableSet, ← measureReal_def, lens_region_integral c r measurableSet_Icc hAb,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : c - r ≤ c - s),
    lens_ftc c r (c - r) (c - s) hr (by linarith) le_rfl (by linarith)]
  have e1 : c - s - c = -s := by ring
  have e2 : c - r - c = -r := by ring
  rw [e1, e2]
  simp only [neg_sq, neg_div, Real.arcsin_neg, sub_self, Real.sqrt_zero, mul_zero, zero_add,
    div_self hr.ne', Real.arcsin_one, Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

private lemma segArea_two_arccos {a h r : ℝ} (hr : 0 < r) (hh : 0 ≤ h)
    (hsq : a ^ 2 + h ^ 2 = r ^ 2) :
    segArea r (2 * Real.arccos (a / r)) = r ^ 2 * Real.arccos (a / r) - a * h := by
  have hle : |a / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    nlinarith [sq_abs a, sq_nonneg h]
  obtain ⟨hl, hu⟩ := abs_le.mp hle
  have hsin : Real.sin (Real.arccos (a / r)) = h / r := by
    rw [Real.sin_arccos]
    have e : 1 - (a / r) ^ 2 = (h / r) ^ 2 := by
      have : r ≠ 0 := hr.ne'
      field_simp; linarith
    rw [e, Real.sqrt_sq (div_nonneg hh hr.le)]
  unfold segArea
  rw [Real.sin_two_mul, Real.cos_arccos hl hu, hsin]
  have : r ≠ 0 := hr.ne'
  field_simp

private def mulUnitLIE (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := z * u
  invFun z := z * star u
  left_inv z := by
    have hmul : u * star u = 1 := by
      rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hu]
      norm_num
    dsimp only
    rw [mul_assoc, hmul, mul_one]
  right_inv z := by
    have hmul : star u * u = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.sq_norm, hu]
      norm_num
    dsimp only
    rw [mul_assoc, hmul, mul_one]
  map_add' x y := add_mul x y u
  map_smul' c x := by
    simp only [Complex.real_smul, RingHom.id_apply, mul_assoc]
  norm_map' z := by
    change ‖z * u‖ = ‖z‖
    rw [norm_mul, hu, mul_one]

private lemma area_overlap2_canonical {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁ : |r₁ - r₂| < d) (h₂ : d < r₁ + r₂) :
    area (Metric.closedBall (0 : ℂ) r₁ ∩ Metric.closedBall (d : ℂ) r₂) =
      lensAreaTextbook r₁ r₂ d := by
  have hd : 0 < d := lt_of_le_of_lt (abs_nonneg _) h₁
  set a₁ := radicalDist r₁ r₂ d
  set a₂ := radicalDist r₂ r₁ d
  have hsum : a₁ + a₂ = d := radicalDist_add_symm hd.ne'
  have ha1_eq : a₁ = (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d) := by
    unfold a₁ radicalDist; field_simp; ring
  have ha2_eq : a₂ = (d ^ 2 + r₂ ^ 2 - r₁ ^ 2) / (2 * d) := by
    unfold a₂ radicalDist; field_simp; ring
  have hsplit : Metric.closedBall (0 : ℂ) r₁ ∩ Metric.closedBall (d : ℂ) r₂ =
      {u : ℂ | u ∈ Metric.closedBall (d : ℂ) r₂ ∧ u.re ≤ d - a₂} ∪
        {u : ℂ | u ∈ Metric.closedBall (0 : ℂ) r₁ ∧ 0 + a₁ < u.re} := by
    have hd_a2 : d - a₂ = a₁ := by linarith
    ext u
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, hd_a2, zero_add]
    have hA : u ∈ Metric.closedBall (0 : ℂ) r₁ ↔ u.re ^ 2 + u.im ^ 2 ≤ r₁ ^ 2 := by
      simpa using lens_mem_closedBall hr₁.le (c := 0) u
    have hB : u ∈ Metric.closedBall (d : ℂ) r₂ ↔ (u.re - d) ^ 2 + u.im ^ 2 ≤ r₂ ^ 2 :=
      lens_mem_closedBall hr₂.le (c := d) u
    rw [hA, hB]
    have hkey : 2 * d * (u.re - a₁) =
        (u.re ^ 2 + u.im ^ 2 - r₁ ^ 2) - ((u.re - d) ^ 2 + u.im ^ 2 - r₂ ^ 2) := by
      rw [ha1_eq]; field_simp; ring
    constructor
    · rintro ⟨ha, hb⟩
      by_cases hx : u.re ≤ a₁
      · exact Or.inl ⟨hb, hx⟩
      · exact Or.inr ⟨ha, not_le.mp hx⟩
    · rintro (⟨hb, hx⟩ | ⟨ha, hx⟩)
      · have : 2 * d * (u.re - a₁) ≤ 0 := by nlinarith
        exact ⟨by linarith, hb⟩
      · have : 0 < 2 * d * (u.re - a₁) := by nlinarith
        exact ⟨ha, by linarith⟩
  have hdisj : Disjoint
      {u : ℂ | u ∈ Metric.closedBall (d : ℂ) r₂ ∧ u.re ≤ d - a₂}
      {u : ℂ | u ∈ Metric.closedBall (0 : ℂ) r₁ ∧ 0 + a₁ < u.re} :=
    Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.2, hsum]
  have hmeas : MeasurableSet {u : ℂ | u ∈ Metric.closedBall (0 : ℂ) r₁ ∧ 0 + a₁ < u.re} :=
    measurableSet_closedBall.inter (measurableSet_lt measurable_const Complex.measurable_re)
  have hfin1 : volume {u : ℂ | u ∈ Metric.closedBall (d : ℂ) r₂ ∧ u.re ≤ d - a₂} ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ h => h.1) measure_closedBall_lt_top.ne
  have hfin2 : volume {u : ℂ | u ∈ Metric.closedBall (0 : ℂ) r₁ ∧ 0 + a₁ < u.re} ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ h => h.1) measure_closedBall_lt_top.ne
  have hhsq_pos : 0 < halfChordSq r₁ r₂ d :=
    div_pos ((heronProd_pos_iff hr₁ hr₂ hd).mpr ⟨h₁, h₂⟩) (by positivity)
  have h1sq : r₁ ^ 2 - a₁ ^ 2 = halfChordSq r₁ r₂ d := (halfChordSq_eq_sub_sq hd.ne').symm
  have h2sq : r₂ ^ 2 - a₂ ^ 2 = halfChordSq r₁ r₂ d := by
    rw [halfChordSq_symm]; exact (halfChordSq_eq_sub_sq hd.ne').symm
  have ha1_abs : |a₁| ≤ r₁ := by
    have : a₁ ^ 2 ≤ r₁ ^ 2 := by linarith
    exact abs_le_of_sq_le_sq this hr₁.le
  have ha2_abs : |a₂| ≤ r₂ := by
    have : a₂ ^ 2 ≤ r₂ ^ 2 := by linarith
    exact abs_le_of_sq_le_sq this hr₂.le
  rw [hsplit, area, measureReal_union hdisj hmeas hfin1 hfin2]
  change area {u : ℂ | u ∈ Metric.closedBall (d : ℂ) r₂ ∧ u.re ≤ d - a₂} +
    area {u : ℂ | u ∈ Metric.closedBall (0 : ℂ) r₁ ∧ 0 + a₁ < u.re} = lensAreaTextbook r₁ r₂ d
  rw [area_segment_left d hr₂ ha2_abs,
    show area {u : ℂ | u ∈ Metric.closedBall (0 : ℂ) r₁ ∧ 0 + a₁ < u.re} =
      r₁ ^ 2 * Real.arccos (a₁ / r₁) - a₁ * Real.sqrt (r₁ ^ 2 - a₁ ^ 2) by
        simpa using area_segment_right 0 hr₁ ha1_abs,
    h1sq, h2sq]
  have hsqrt : d * Real.sqrt (halfChordSq r₁ r₂ d) = (1 / 2) * Real.sqrt (heronProd r₁ r₂ d) := by
    unfold halfChordSq
    have h4d : (4 * d ^ 2 : ℝ) = (2 * d) ^ 2 := by ring
    rw [h4d, Real.sqrt_div (heronProd_pos_iff hr₁ hr₂ hd |>.mpr ⟨h₁, h₂⟩).le,
      Real.sqrt_sq (by linarith : 0 ≤ 2 * d)]
    field_simp
  have ha1_div : a₁ / r₁ = (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d * r₁) := by
    rw [ha1_eq]; field_simp
  have ha2_div : a₂ / r₂ = (d ^ 2 + r₂ ^ 2 - r₁ ^ 2) / (2 * d * r₂) := by
    rw [ha2_eq]; field_simp
  rw [ha1_div, ha2_div]
  unfold lensAreaTextbook
  have hcomb : a₂ * Real.sqrt (halfChordSq r₁ r₂ d) + a₁ * Real.sqrt (halfChordSq r₁ r₂ d) =
      d * Real.sqrt (halfChordSq r₁ r₂ d) := by
    rw [← add_mul, add_comm, hsum]
  linarith

/-- **Relation between `atan2(h, a)` and `arccos(a / r)`** when `a² + h² = r²` and `h > 0`, `r > 0`:
`atan2 h a = arccos (a / r)`. -/
theorem atan2_eq_arccos_of_sq_add_sq {a h r : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hsq : a ^ 2 + h ^ 2 = r ^ 2) :
    atan2 h a = Real.arccos (a / r) := by
  let z : ℂ := ⟨a, h⟩
  have hnorm : ‖z‖ = r := by
    have : ‖z‖ ^ 2 = r ^ 2 := by rw [norm_sq_eq_re_sq_add_im_sq]; exact hsq
    nlinarith [norm_nonneg z]
  have hcos : Real.cos z.arg = a / r := by
    rw [Complex.cos_arg (by intro h0; rw [h0, norm_zero] at hnorm; linarith), hnorm]
  have hnn : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hh.le
  have hle : z.arg ≤ Real.pi := Complex.arg_le_pi z
  rw [← hcos, Real.arccos_cos hnn hle]
  rfl

/-- **Equivalence of stable lens formula and Paper Eq. (1)** for all crossing circles
`|r₁ - r₂| < d < r₁ + r₂`. -/
theorem lensAreaStable_eq_textbook {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁ : |r₁ - r₂| < d) (h₂ : d < r₁ + r₂) :
    lensAreaStable r₁ r₂ d = lensAreaTextbook r₁ r₂ d := by
  have hd : 0 < d := lt_of_le_of_lt (abs_nonneg _) h₁
  have hheron_pos : 0 < heronProd r₁ r₂ d := (heronProd_pos_iff hr₁ hr₂ hd).mpr ⟨h₁, h₂⟩
  have hhsq_pos : 0 < halfChordSq r₁ r₂ d := div_pos hheron_pos (by positivity)
  set h := Real.sqrt (halfChordSq r₁ r₂ d)
  set a₁ := radicalDist r₁ r₂ d
  set a₂ := radicalDist r₂ r₁ d
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hhsq_pos
  have hsq1 : a₁ ^ 2 + h ^ 2 = r₁ ^ 2 := by
    rw [Real.sq_sqrt hhsq_pos.le, halfChordSq_eq_sub_sq hd.ne']; ring
  have hsq2 : a₂ ^ 2 + h ^ 2 = r₂ ^ 2 := by
    rw [Real.sq_sqrt hhsq_pos.le, halfChordSq_symm, halfChordSq_eq_sub_sq hd.ne']; ring
  unfold lensAreaStable
  rw [ite_eq_right (not_le.mpr h₂), ite_eq_right (not_le.mpr h₁)]
  dsimp only
  change segArea r₁ (2 * atan2 h a₁) + segArea r₂ (2 * atan2 h a₂) = lensAreaTextbook r₁ r₂ d
  rw [atan2_eq_arccos_of_sq_add_sq hr₁ hh_pos hsq1,
    atan2_eq_arccos_of_sq_add_sq hr₂ hh_pos hsq2,
    segArea_two_arccos hr₁ hh_pos.le hsq1,
    segArea_two_arccos hr₂ hh_pos.le hsq2]
  have hsum : a₁ + a₂ = d := radicalDist_add_symm hd.ne'
  have hsqrt : d * h = (1 / 2) * Real.sqrt (heronProd r₁ r₂ d) := by
    change d * Real.sqrt (halfChordSq r₁ r₂ d) = (1 / 2) * Real.sqrt (heronProd r₁ r₂ d)
    unfold halfChordSq
    have h4d : (4 * d ^ 2 : ℝ) = (2 * d) ^ 2 := by ring
    rw [h4d, Real.sqrt_div hheron_pos.le, Real.sqrt_sq (by linarith : 0 ≤ 2 * d)]
    field_simp
  have ha1_div : a₁ / r₁ = (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d * r₁) := by
    unfold a₁ radicalDist; field_simp; ring
  have ha2_div : a₂ / r₂ = (d ^ 2 + r₂ ^ 2 - r₁ ^ 2) / (2 * d * r₂) := by
    unfold a₂ radicalDist; field_simp; ring
  rw [ha1_div, ha2_div]
  unfold lensAreaTextbook
  have : a₁ * h + a₂ * h = d * h := by rw [← add_mul, hsum]
  linarith

/-- **Exact area of the intersection of any two discs** equals `lensAreaStable`
(Paper Sect. 2.4 & `core.py:lens_area`). -/
theorem area_overlap2_eq_lensAreaStable (D₁ D₂ : Disk) :
    area (overlap2 D₁ D₂) = lensAreaStable D₁.radius D₂.radius (dist D₁.center D₂.center) := by
  set r₁ := D₁.radius
  set r₂ := D₂.radius
  set d := dist D₁.center D₂.center
  unfold lensAreaStable
  by_cases hge : r₁ + r₂ ≤ d
  · rw [ite_eq_left hge]
    exact area_overlap2_eq_zero_of_ge hge
  · rw [ite_eq_right hge]
    by_cases hle : d ≤ |r₁ - r₂|
    · rw [ite_eq_left hle]
      rcases le_total r₁ r₂ with hr | hr
      · rw [abs_of_nonpos (by linarith), min_eq_left hr] at *
        have hsub : dist D₁.center D₂.center + D₁.radius ≤ D₂.radius := by linarith
        rw [containment_overlap2 hsub, area_closed, Disk.diskArea]
      · rw [abs_of_nonneg (by linarith), min_eq_right hr] at *
        have hsub : dist D₂.center D₁.center + D₂.radius ≤ D₁.radius := by
          rw [dist_comm]; linarith
        have hcomm : overlap2 D₁ D₂ = overlap2 D₂ D₁ := inter_comm _ _
        rw [hcomm, containment_overlap2 hsub, area_closed, Disk.diskArea]
    · rw [ite_eq_right hle]
      have h₁ : |r₁ - r₂| < d := not_le.mp hle
      have h₂ : d < r₁ + r₂ := not_le.mp hge
      have hd : 0 < d := lt_of_le_of_lt (abs_nonneg _) h₁
      set u : ℂ := (D₂.center - D₁.center) / (d : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le]
        have : ‖D₂.center - D₁.center‖ = d := by rw [← Complex.dist_eq, dist_comm]
        rw [this, div_self hd.ne']
      let e := mulUnitLIE u hu_norm
      have hmp : MeasurePreserving (fun z : ℂ => e z + D₁.center) volume volume :=
        (measurePreserving_add_right volume D₁.center).comp e.measurePreserving
      have hpre : (fun z : ℂ => e z + D₁.center) ⁻¹' overlap2 D₁ D₂ =
          Metric.closedBall (0 : ℂ) r₁ ∩ Metric.closedBall (d : ℂ) r₂ := by
        ext z
        simp only [Set.mem_preimage, overlap2, Disk.closed, Set.mem_inter_iff,
          Metric.mem_closedBall, dist_eq_norm, sub_zero]
        have hdu : (d : ℂ) * u = D₂.center - D₁.center := by
          have : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
          exact mul_div_cancel₀ _ this
        have h1 : ‖e z + D₁.center - D₁.center‖ = ‖z‖ := by
          rw [add_sub_cancel_right]; exact e.norm_map z
        have h2 : ‖e z + D₁.center - D₂.center‖ = ‖z - (d : ℂ)‖ := by
          have : e z + D₁.center - D₂.center = e (z - (d : ℂ)) := by
            change z * u + D₁.center - D₂.center = (z - (d : ℂ)) * u
            rw [sub_mul, hdu]; ring
          rw [this]; exact e.norm_map (z - (d : ℂ))
        rw [h1, h2]
      have hmeas : MeasurableSet (overlap2 D₁ D₂) :=
        measurableSet_closedBall.inter measurableSet_closedBall
      have harea : area (overlap2 D₁ D₂) =
          area (Metric.closedBall (0 : ℂ) r₁ ∩ Metric.closedBall (d : ℂ) r₂) := by
        rw [← hpre, area, area, measureReal_def, measureReal_def,
          hmp.measure_preimage hmeas.nullMeasurableSet]
      rw [harea, area_overlap2_canonical D₁.radius_pos D₂.radius_pos h₁ h₂]
      have heq := lensAreaStable_eq_textbook D₁.radius_pos D₂.radius_pos h₁ h₂
      unfold lensAreaStable at heq
      rw [ite_eq_right (not_le.mpr h₂), ite_eq_right (not_le.mpr h₁)] at heq
      exact heq.symm

/-- **Exact area of two crossing discs** equals the textbook formula Paper Eq. (1). -/
theorem area_overlap2_eq_lensAreaTextbook {D₁ D₂ : Disk}
    (h₁ : |D₁.radius - D₂.radius| < dist D₁.center D₂.center)
    (h₂ : dist D₁.center D₂.center < D₁.radius + D₂.radius) :
    area (overlap2 D₁ D₂) = lensAreaTextbook D₁.radius D₂.radius (dist D₁.center D₂.center) := by
  rw [area_overlap2_eq_lensAreaStable, lensAreaStable_eq_textbook D₁.radius_pos D₂.radius_pos h₁ h₂]

private lemma chord_sqrt_eq {r φ : ℝ} (hr : 0 < r) :
    Real.sqrt (4 * r ^ 2 - (2 * r * Real.sin φ) ^ 2) = 2 * r * |Real.cos φ| := by
  have e : 4 * r ^ 2 - (2 * r * Real.sin φ) ^ 2 = (2 * r * Real.cos φ) ^ 2 := by
    have := Real.sin_sq_add_cos_sq φ
    nlinarith
  rw [e, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < 2 * r)]

/-- **Minor segment chord identity** (`0 < Δθ ≤ π`):
`r² / 2 * (Δθ - sin Δθ) = r² arcsin(c / 2r) - (c / 4) √(4r² - c²)` for `c = 2r sin(Δθ/2)`. -/
theorem segArea_eq_minorSegChord {r Δθ : ℝ} (hr : 0 < r) (h0 : 0 < Δθ) (h1 : Δθ ≤ Real.pi) :
    segArea r Δθ = minorSegChord r (2 * r * Real.sin (Δθ / 2)) := by
  set φ := Δθ / 2
  have hΔ : Δθ = 2 * φ := by ring
  have hcos : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have harcsin : Real.arcsin (Real.sin φ) = φ := Real.arcsin_sin (by linarith) (by linarith)
  have hdiv : 2 * r * Real.sin φ / (2 * r) = Real.sin φ := by
    have : (2 * r : ℝ) ≠ 0 := by linarith
    field_simp
  unfold segArea minorSegChord
  rw [hdiv, harcsin, chord_sqrt_eq hr, abs_of_nonneg hcos, hΔ, Real.sin_two_mul]
  ring

/-- **Major/reflex segment chord identity** (Gordon & Agol 2022, App. B; `π < Δθ < 2π`):
`r² / 2 * (Δθ - sin Δθ) = r² (π - arcsin(c / 2r)) + (c / 4) √(4r² - c²)`. -/
theorem segArea_eq_majorSegGordonAgol {r Δθ : ℝ} (hr : 0 < r)
    (h0 : Real.pi < Δθ) (h1 : Δθ < 2 * Real.pi) :
    segArea r Δθ = majorSegGordonAgol r (2 * r * Real.sin (Δθ / 2)) := by
  set φ := Δθ / 2
  have hΔ : Δθ = 2 * φ := by ring
  have hcos : Real.cos φ ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have harcsin : Real.arcsin (Real.sin φ) = Real.pi - φ := by
    rw [← Real.sin_pi_sub φ]
    exact Real.arcsin_sin (by linarith) (by linarith)
  have hdiv : 2 * r * Real.sin φ / (2 * r) = Real.sin φ := by
    have : (2 * r : ℝ) ≠ 0 := by linarith
    field_simp
  unfold segArea majorSegGordonAgol
  rw [hdiv, harcsin, chord_sqrt_eq hr, abs_of_nonpos hcos, hΔ, Real.sin_two_mul]
  ring

/-- Continuity of Fewell's Eq. (16) at the transition `Δθ = π` (Paper Sect. 3.2, L384–386):
at `c = 2r`, Fewell's formula agrees with the exact semicircle area `π r² / 2`. -/
theorem majorSegFewellWrong_at_pi {r : ℝ} (hr : 0 < r) :
    majorSegFewellWrong r (2 * r) = segArea r Real.pi := by
  have hdiv : 2 * r / (2 * r) = 1 := div_self (by linarith)
  unfold majorSegFewellWrong segArea
  rw [hdiv, Real.arcsin_one, Real.sin_pi]
  have hzero : 4 * r ^ 2 - (2 * r) ^ 2 = 0 := by ring
  rw [hzero, Real.sqrt_zero]
  ring

/-- **Exact error of Fewell (2006) Eq. (16) / Kipping (2011) Eq. (37)** for reflex arcs
`π < Δθ < 2π` (Paper Sect. 1, L75–86; Sect. 3.2): the historical formula strictly underestimates
the true segment area by `r² (Δθ - π) > 0`. -/
theorem majorSegFewellWrong_error {r Δθ : ℝ} (hr : 0 < r)
    (h0 : Real.pi < Δθ) (h1 : Δθ < 2 * Real.pi) :
    segArea r Δθ - majorSegFewellWrong r (2 * r * Real.sin (Δθ / 2)) =
      r ^ 2 * (Δθ - Real.pi) := by
  rw [segArea_eq_majorSegGordonAgol hr h0 h1]
  unfold majorSegGordonAgol majorSegFewellWrong
  set φ := Δθ / 2
  have hΔ : Δθ = 2 * φ := by ring
  have hdiv : 2 * r * Real.sin φ / (2 * r) = Real.sin φ := by
    have : (2 * r : ℝ) ≠ 0 := by linarith
    field_simp
  have harcsin : Real.arcsin (Real.sin φ) = Real.pi - φ := by
    rw [← Real.sin_pi_sub φ]
    exact Real.arcsin_sin (by linarith) (by linarith)
  rw [hdiv, harcsin, hΔ]
  ring

end Reuleaux
