import Reuleaux.Defs

/-!
# Circle Crossings and Kahan's Stable Heron Formula

Proves Item 2 (Paper Sect. 2.4, Eq. (5), L257–267; `core.py:140–196`):
* Radical-line distances `a₁ = ((d - r₂)(d + r₂) + r₁²) / (2 d)` and `a₂`, with `a₁ + a₂ = d`.
* The crossing identity `4 d² h² = 16 Δ(r₁, r₂, d)² = Π`, where `h² = r₁² - a₁² = r₂² - a₂²`.
* Exact algebraic identity between `4 d² h²` and Kahan's sorted, bracketed Heron product
  `[α + (β + γ)][γ - (α - β)][γ + (α - β)][α + (β - γ)]` (Paper Eq. (5), `core.py:_half_chord2`).
* Exact characterisation of `C₁ ∩ C₂ = {p₊, p₋}` when `|r₁ - r₂| < d < r₁ + r₂`, distinctness
  `p₊ ≠ p₋`, and orientation (`p₊` strictly to the left of `o₁ → o₂`).
-/

noncomputable section

open Metric Set Real

namespace Reuleaux

/-- Signed distance `a₁` from centre `o₁` to the radical line along `o₁ → o₂`
(Paper Sect. 2.4, L258; `core.py:168, 184`). -/
def radicalDist (r₁ r₂ d : ℝ) : ℝ :=
  ((d - r₂) * (d + r₂) + r₁ ^ 2) / (2 * d)

/-- Squared half-chord `h² = Π / (4 d²)` (`core.py:_half_chord2`). -/
def halfChordSq (r₁ r₂ d : ℝ) : ℝ :=
  heronProd r₁ r₂ d / (4 * d ^ 2)

/-- Three-element descending sort matching `core.py:145–153`. -/
def sortedTriple3 (r₁ r₂ d : ℝ) : ℝ × ℝ × ℝ :=
  let (a, b) := if r₁ < r₂ then (r₂, r₁) else (r₁, r₂)
  let (b, c) := if b < d then (d, b) else (b, d)
  let (a, b) := if a < b then (b, a) else (a, b)
  (a, b, c)

/-- Crossing point of `C₁` and `C₂` lying to the left of `o₁ → o₂` (`p` in `core.py:195`). -/
def crossingLeft (D₁ D₂ : Disk) : ℂ :=
  let d := dist D₁.center D₂.center
  let u := (D₂.center - D₁.center) / (d : ℂ)
  let a := radicalDist D₁.radius D₂.radius d
  let h := Real.sqrt (halfChordSq D₁.radius D₂.radius d)
  D₁.center + (a : ℂ) * u + (h : ℂ) * (Complex.I * u)

/-- Crossing point of `C₁` and `C₂` lying to the right of `o₁ → o₂` (`q` in `core.py:195`). -/
def crossingRight (D₁ D₂ : Disk) : ℂ :=
  let d := dist D₁.center D₂.center
  let u := (D₂.center - D₁.center) / (d : ℂ)
  let a := radicalDist D₁.radius D₂.radius d
  let h := Real.sqrt (halfChordSq D₁.radius D₂.radius d)
  D₁.center + (a : ℂ) * u - (h : ℂ) * (Complex.I * u)

/-- The two radical-line signed distances sum to the centre separation `d`. -/
theorem radicalDist_add_symm {r₁ r₂ d : ℝ} (hd : d ≠ 0) :
    radicalDist r₁ r₂ d + radicalDist r₂ r₁ d = d := by
  unfold radicalDist
  field_simp
  ring

/-- **Crossing formula (Heron product form)**: `4 d² (r₁² - a₁²) = Π`. -/
theorem four_mul_d_sq_mul_h_sq_eq_heronProd {r₁ r₂ d : ℝ} (hd : d ≠ 0) :
    4 * d ^ 2 * (r₁ ^ 2 - (radicalDist r₁ r₂ d) ^ 2) = heronProd r₁ r₂ d := by
  unfold radicalDist heronProd
  field_simp
  ring

/-- **Crossing formula (Heron area squared form)** (Paper Sect. 2.4, L259–260):
`4 d² h² = 16 Δ(r₁, r₂, d)²` where `Δ² = s (s - r₁) (s - r₂) (s - d)` with `s = (r₁ + r₂ + d)/2`. -/
theorem four_mul_d_sq_mul_h_sq_eq_sixteen_heron_sq {r₁ r₂ d : ℝ} (hd : d ≠ 0) :
    let s := (r₁ + r₂ + d) / 2
    4 * d ^ 2 * (r₁ ^ 2 - (radicalDist r₁ r₂ d) ^ 2) =
      16 * (s * (s - r₁) * (s - r₂) * (s - d)) := by
  dsimp only
  rw [four_mul_d_sq_mul_h_sq_eq_heronProd hd]
  unfold heronProd
  ring

/-- Equivalence `h² = r₁² - a₁²`. -/
theorem halfChordSq_eq_sub_sq {r₁ r₂ d : ℝ} (hd : d ≠ 0) :
    halfChordSq r₁ r₂ d = r₁ ^ 2 - (radicalDist r₁ r₂ d) ^ 2 := by
  unfold halfChordSq
  rw [← four_mul_d_sq_mul_h_sq_eq_heronProd hd]
  field_simp

/-- Symmetry `h²(r₁, r₂, d) = h²(r₂, r₁, d)`, so also `h² = r₂² - a₂²`. -/
theorem halfChordSq_symm (r₁ r₂ d : ℝ) :
    halfChordSq r₁ r₂ d = halfChordSq r₂ r₁ d := by
  unfold halfChordSq heronProd
  ring

/-- Kahan's bracketed product equals `heronProd` for `(r₁, r₂, d)` directly. -/
theorem kahanHeronProd_eq_heronProd (r₁ r₂ d : ℝ) :
    kahanHeronProd r₁ r₂ d = heronProd r₁ r₂ d := by
  unfold kahanHeronProd heronProd
  ring

/-- Kahan's product is symmetric in its first two arguments. -/
theorem kahanHeronProd_swap12 (α β γ : ℝ) :
    kahanHeronProd β α γ = kahanHeronProd α β γ := by
  unfold kahanHeronProd
  ring

/-- Kahan's product is symmetric in its last two arguments. -/
theorem kahanHeronProd_swap23 (α β γ : ℝ) :
    kahanHeronProd α γ β = kahanHeronProd α β γ := by
  unfold kahanHeronProd
  ring

/-- **Paper Eq. (5) & `core.py:_half_chord2`**: sorting `(r₁, r₂, d)` into `α ≥ β ≥ γ` and
evaluating Kahan's bracketed product reproduces `4 d² h² = Π` identically. -/
theorem sortedTriple3_spec (r₁ r₂ d : ℝ) :
    let (α, β, γ) := sortedTriple3 r₁ r₂ d
    β ≤ α ∧ γ ≤ β ∧ kahanHeronProd α β γ = heronProd r₁ r₂ d := by
  unfold sortedTriple3 kahanHeronProd heronProd
  dsimp only
  split_ifs <;> dsimp only <;> refine ⟨by linarith, by linarith, by ring⟩

/-- Positivity criterion: `Π > 0` iff the two circles cross transversally
(`|r₁ - r₂| < d < r₁ + r₂`). -/
theorem heronProd_pos_iff {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hd : 0 < d) :
    0 < heronProd r₁ r₂ d ↔ |r₁ - r₂| < d ∧ d < r₁ + r₂ := by
  unfold heronProd
  constructor
  · intro h
    have hsum : 0 < d + r₁ + r₂ := by linarith
    have hprod : 0 < (-d + r₁ + r₂) * (d + r₁ - r₂) * (d - r₁ + r₂) := by nlinarith
    have hf1 : 0 < -d + r₁ + r₂ := by
      by_contra hc
      have h23 : 0 < (d + r₁ - r₂) * (d - r₁ + r₂) := mul_pos (by linarith) (by linarith)
      nlinarith
    have hf2 : 0 < d + r₁ - r₂ := by
      by_contra hc
      have h13 : 0 < (-d + r₁ + r₂) * (d - r₁ + r₂) := mul_pos hf1 (by linarith)
      nlinarith
    have hf3 : 0 < d - r₁ + r₂ := by
      by_contra hc
      have h12 : 0 < (-d + r₁ + r₂) * (d + r₁ - r₂) := mul_pos hf1 hf2
      nlinarith
    rw [abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    rw [abs_lt] at h₁
    have hf1 : 0 < -d + r₁ + r₂ := by linarith
    have hf2 : 0 < d + r₁ - r₂ := by linarith
    have hf3 : 0 < d - r₁ + r₂ := by linarith
    have hf4 : 0 < d + r₁ + r₂ := by linarith
    positivity

/-- For crossing circles, `halfChordSq` is strictly positive. -/
theorem halfChordSq_pos {D₁ D₂ : Disk}
    (h₁ : |D₁.radius - D₂.radius| < dist D₁.center D₂.center)
    (h₂ : dist D₁.center D₂.center < D₁.radius + D₂.radius) :
    0 < halfChordSq D₁.radius D₂.radius (dist D₁.center D₂.center) := by
  have hd : 0 < dist D₁.center D₂.center := lt_of_le_of_lt (abs_nonneg _) h₁
  unfold halfChordSq
  exact div_pos
    ((heronProd_pos_iff D₁.radius_pos D₂.radius_pos hd).mpr ⟨h₁, h₂⟩)
    (by positivity)

private lemma norm_unit_dir {D₁ D₂ : Disk} (hd : 0 < dist D₁.center D₂.center) :
    ‖(D₂.center - D₁.center) / (dist D₁.center D₂.center : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le]
  have hnorm : ‖D₂.center - D₁.center‖ = dist D₁.center D₂.center := by
    rw [dist_comm, Complex.dist_eq]
  rw [hnorm, div_self hd.ne']

private lemma normSq_unit_dir {D₁ D₂ : Disk} (hd : 0 < dist D₁.center D₂.center) :
    Complex.normSq ((D₂.center - D₁.center) / (dist D₁.center D₂.center : ℂ)) = 1 := by
  rw [← Complex.sq_norm, norm_unit_dir hd, one_pow]

private lemma cross_mul_right (c₁ c₂ u : ℂ) :
    cross (c₁ * u) (c₂ * u) = cross c₁ c₂ * Complex.normSq u := by
  unfold cross
  simp only [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private lemma mem_circle_inter_iff_xy {D₁ D₂ : Disk} {z : ℂ}
    (hd : 0 < dist D₁.center D₂.center) :
    let d := dist D₁.center D₂.center
    let u := (D₂.center - D₁.center) / (d : ℂ)
    let w := (z - D₁.center) / u
    z ∈ D₁.circle ∩ D₂.circle ↔
      w.re ^ 2 + w.im ^ 2 = D₁.radius ^ 2 ∧
      (w.re - d) ^ 2 + w.im ^ 2 = D₂.radius ^ 2 := by
  dsimp only
  set d := dist D₁.center D₂.center
  set u := (D₂.center - D₁.center) / (d : ℂ)
  set w := (z - D₁.center) / u
  have hu_norm : ‖u‖ = 1 := norm_unit_dir hd
  have hu_ne : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu_norm
    norm_num at hu_norm
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hz1 : z - D₁.center = w * u := (div_mul_cancel₀ _ hu_ne).symm
  have hdu : D₂.center - D₁.center = (d : ℂ) * u := (mul_div_cancel₀ _ hd_ne).symm
  have hz2 : z - D₂.center = (w - (d : ℂ)) * u := by
    calc z - D₂.center
        = (z - D₁.center) - (D₂.center - D₁.center) := by ring
      _ = w * u - (d : ℂ) * u := by rw [hz1, hdu]
      _ = (w - (d : ℂ)) * u := by ring
  have hdist1 : dist z D₁.center = ‖w‖ := by
    rw [Complex.dist_eq, hz1, norm_mul, hu_norm, mul_one]
  have hdist2 : dist z D₂.center = ‖w - (d : ℂ)‖ := by
    rw [Complex.dist_eq, hz2, norm_mul, hu_norm, mul_one]
  have hsq1 : dist z D₁.center = D₁.radius ↔ w.re ^ 2 + w.im ^ 2 = D₁.radius ^ 2 := by
    rw [hdist1]
    constructor
    · intro h
      have h' : ‖w‖ ^ 2 = D₁.radius ^ 2 := by rw [h]
      rw [Complex.sq_norm, Complex.normSq_apply] at h'
      linarith [sq w.re, sq w.im]
    · intro h
      have h' : ‖w‖ ^ 2 = D₁.radius ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        linarith [sq w.re, sq w.im]
      nlinarith [norm_nonneg w, D₁.radius_pos]
  have hsq2 : dist z D₂.center = D₂.radius ↔ (w.re - d) ^ 2 + w.im ^ 2 = D₂.radius ^ 2 := by
    rw [hdist2]
    constructor
    · intro h
      have h' : ‖w - (d : ℂ)‖ ^ 2 = D₂.radius ^ 2 := by rw [h]
      rw [Complex.sq_norm, Complex.normSq_apply] at h'
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
        sub_zero] at h'
      linarith [sq (w.re - d), sq w.im]
    · intro h
      have h' : ‖w - (d : ℂ)‖ ^ 2 = D₂.radius ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
        linarith [sq (w.re - d), sq w.im]
      nlinarith [norm_nonneg (w - (d : ℂ)), D₂.radius_pos]
  simp only [Set.mem_inter_iff, Disk.circle, Metric.mem_sphere, hsq1, hsq2]

/-- **Exact two-point intersection of crossing circles**: when `|r₁ - r₂| < d < r₁ + r₂`,
`C₁ ∩ C₂ = {crossingLeft D₁ D₂, crossingRight D₁ D₂}`. -/
theorem circle_inter_eq_pair {D₁ D₂ : Disk}
    (h₁ : |D₁.radius - D₂.radius| < dist D₁.center D₂.center)
    (h₂ : dist D₁.center D₂.center < D₁.radius + D₂.radius) :
    D₁.circle ∩ D₂.circle = {crossingLeft D₁ D₂, crossingRight D₁ D₂} := by
  have hd : 0 < dist D₁.center D₂.center := lt_of_le_of_lt (abs_nonneg _) h₁
  have hhsq_pos : 0 < halfChordSq D₁.radius D₂.radius (dist D₁.center D₂.center) :=
    halfChordSq_pos h₁ h₂
  set d := dist D₁.center D₂.center
  set u := (D₂.center - D₁.center) / (d : ℂ)
  set a := radicalDist D₁.radius D₂.radius d
  set h := Real.sqrt (halfChordSq D₁.radius D₂.radius d)
  have hu_norm : ‖u‖ = 1 := norm_unit_dir hd
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, norm_zero] at hu_norm
    norm_num at hu_norm
  have hh_sq : h ^ 2 = D₁.radius ^ 2 - a ^ 2 := by
    rw [Real.sq_sqrt hhsq_pos.le, halfChordSq_eq_sub_sq hd.ne']
  have ha_sub_sq : (a - d) ^ 2 + h ^ 2 = D₂.radius ^ 2 := by
    rw [hh_sq]
    change (radicalDist D₁.radius D₂.radius d - d) ^ 2 +
      (D₁.radius ^ 2 - (radicalDist D₁.radius D₂.radius d) ^ 2) = D₂.radius ^ 2
    unfold radicalDist
    field_simp
    ring
  ext z
  have hmem := mem_circle_inter_iff_xy (D₁ := D₁) (D₂ := D₂) (z := z) hd
  dsimp only at hmem
  rw [hmem, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz1, hz2⟩
    set w := (z - D₁.center) / u
    have hre : w.re = a := by
      change w.re = radicalDist D₁.radius D₂.radius d
      unfold radicalDist
      have hdiff : 2 * d * w.re = (d - D₂.radius) * (d + D₂.radius) + D₁.radius ^ 2 := by
        linarith
      field_simp
      linarith
    have him_sq : w.im ^ 2 = h ^ 2 := by
      rw [hh_sq, ← hre]
      linarith
    have him : w.im = h ∨ w.im = -h := sq_eq_sq_iff_eq_or_eq_neg.mp him_sq
    have hz_eq : z = D₁.center + w * u := by
      rw [div_mul_cancel₀ _ hu_ne]
      ring
    have hw_decomp : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    rcases him with hp | hn
    · left
      rw [hz_eq, hw_decomp, hre, hp]
      unfold crossingLeft
      dsimp only
      change D₁.center + ((a : ℂ) + (h : ℂ) * Complex.I) * u =
        D₁.center + (a : ℂ) * u + (h : ℂ) * (Complex.I * u)
      ring
    · right
      rw [hz_eq, hw_decomp, hre, hn]
      unfold crossingRight
      dsimp only
      change D₁.center + ((a : ℂ) + ((-h : ℝ) : ℂ) * Complex.I) * u =
        D₁.center + (a : ℂ) * u - (h : ℂ) * (Complex.I * u)
      push_cast
      ring
  · rintro (rfl | rfl)
    · have hw : (crossingLeft D₁ D₂ - D₁.center) / u = (a : ℂ) + (h : ℂ) * Complex.I := by
        have hnum : crossingLeft D₁ D₂ - D₁.center = ((a : ℂ) + (h : ℂ) * Complex.I) * u := by
          unfold crossingLeft
          dsimp only
          change D₁.center + (a : ℂ) * u + (h : ℂ) * (Complex.I * u) - D₁.center =
            ((a : ℂ) + (h : ℂ) * Complex.I) * u
          ring
        rw [hnum, mul_div_cancel_right₀ _ hu_ne]
      change ((crossingLeft D₁ D₂ - D₁.center) / u).re ^ 2 +
          ((crossingLeft D₁ D₂ - D₁.center) / u).im ^ 2 = D₁.radius ^ 2 ∧
        (((crossingLeft D₁ D₂ - D₁.center) / u).re - d) ^ 2 +
          ((crossingLeft D₁ D₂ - D₁.center) / u).im ^ 2 = D₂.radius ^ 2
      rw [hw]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      exact ⟨by linarith [hh_sq], ha_sub_sq⟩
    · have hw : (crossingRight D₁ D₂ - D₁.center) / u = (a : ℂ) - (h : ℂ) * Complex.I := by
        have hnum : crossingRight D₁ D₂ - D₁.center = ((a : ℂ) - (h : ℂ) * Complex.I) * u := by
          unfold crossingRight
          dsimp only
          change D₁.center + (a : ℂ) * u - (h : ℂ) * (Complex.I * u) - D₁.center =
            ((a : ℂ) - (h : ℂ) * Complex.I) * u
          ring
        rw [hnum, mul_div_cancel_right₀ _ hu_ne]
      change ((crossingRight D₁ D₂ - D₁.center) / u).re ^ 2 +
          ((crossingRight D₁ D₂ - D₁.center) / u).im ^ 2 = D₁.radius ^ 2 ∧
        (((crossingRight D₁ D₂ - D₁.center) / u).re - d) ^ 2 +
          ((crossingRight D₁ D₂ - D₁.center) / u).im ^ 2 = D₂.radius ^ 2
      rw [hw]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero,
        Complex.sub_im, Complex.mul_im, zero_sub]
      constructor
      · linarith [hh_sq]
      · linarith [ha_sub_sq]

/-- `crossingLeft` lies strictly to the left of `o₁ → o₂` (`core.py:178`). -/
theorem cross_crossingLeft_pos {D₁ D₂ : Disk}
    (h₁ : |D₁.radius - D₂.radius| < dist D₁.center D₂.center)
    (h₂ : dist D₁.center D₂.center < D₁.radius + D₂.radius) :
    0 < cross (D₂.center - D₁.center) (crossingLeft D₁ D₂ - D₁.center) := by
  have hd : 0 < dist D₁.center D₂.center := lt_of_le_of_lt (abs_nonneg _) h₁
  have hh : 0 < Real.sqrt (halfChordSq D₁.radius D₂.radius (dist D₁.center D₂.center)) :=
    Real.sqrt_pos.mpr (halfChordSq_pos h₁ h₂)
  set d := dist D₁.center D₂.center
  set u := (D₂.center - D₁.center) / (d : ℂ)
  set a := radicalDist D₁.radius D₂.radius d
  set h := Real.sqrt (halfChordSq D₁.radius D₂.radius d)
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hdu : D₂.center - D₁.center = (d : ℂ) * u := (mul_div_cancel₀ _ hd_ne).symm
  have hpu : crossingLeft D₁ D₂ - D₁.center = ((a : ℂ) + (h : ℂ) * Complex.I) * u := by
    unfold crossingLeft
    dsimp only
    change D₁.center + (a : ℂ) * u + (h : ℂ) * (Complex.I * u) - D₁.center =
      ((a : ℂ) + (h : ℂ) * Complex.I) * u
    ring
  rw [hdu, hpu, cross_mul_right, normSq_unit_dir hd, mul_one]
  unfold cross
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_self, add_zero, zero_add, zero_mul, sub_zero]
  exact mul_pos hd hh

/-- `crossingRight` lies strictly to the right of `o₁ → o₂`. -/
theorem cross_crossingRight_neg {D₁ D₂ : Disk}
    (h₁ : |D₁.radius - D₂.radius| < dist D₁.center D₂.center)
    (h₂ : dist D₁.center D₂.center < D₁.radius + D₂.radius) :
    cross (D₂.center - D₁.center) (crossingRight D₁ D₂ - D₁.center) < 0 := by
  have hd : 0 < dist D₁.center D₂.center := lt_of_le_of_lt (abs_nonneg _) h₁
  have hh : 0 < Real.sqrt (halfChordSq D₁.radius D₂.radius (dist D₁.center D₂.center)) :=
    Real.sqrt_pos.mpr (halfChordSq_pos h₁ h₂)
  set d := dist D₁.center D₂.center
  set u := (D₂.center - D₁.center) / (d : ℂ)
  set a := radicalDist D₁.radius D₂.radius d
  set h := Real.sqrt (halfChordSq D₁.radius D₂.radius d)
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hdu : D₂.center - D₁.center = (d : ℂ) * u := (mul_div_cancel₀ _ hd_ne).symm
  have hpu : crossingRight D₁ D₂ - D₁.center = ((a : ℂ) - (h : ℂ) * Complex.I) * u := by
    unfold crossingRight
    dsimp only
    change D₁.center + (a : ℂ) * u - (h : ℂ) * (Complex.I * u) - D₁.center =
      ((a : ℂ) - (h : ℂ) * Complex.I) * u
    ring
  rw [hdu, hpu, cross_mul_right, normSq_unit_dir hd, mul_one]
  unfold cross
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_self, zero_sub, zero_mul, sub_zero]
  nlinarith

/-- The two crossing points of crossing circles are distinct. -/
theorem crossingLeft_ne_crossingRight {D₁ D₂ : Disk}
    (h₁ : |D₁.radius - D₂.radius| < dist D₁.center D₂.center)
    (h₂ : dist D₁.center D₂.center < D₁.radius + D₂.radius) :
    crossingLeft D₁ D₂ ≠ crossingRight D₁ D₂ := by
  intro heq
  have hp := cross_crossingLeft_pos h₁ h₂
  have hn := cross_crossingRight_neg h₁ h₂
  rw [heq] at hp
  linarith

/-- Swapping the two circles swaps left and right crossings. -/
theorem crossingLeft_symm {D₁ D₂ : Disk}
    (h₁ : |D₁.radius - D₂.radius| < dist D₁.center D₂.center)
    (h₂ : dist D₁.center D₂.center < D₁.radius + D₂.radius) :
    crossingLeft D₂ D₁ = crossingRight D₁ D₂ := by
  have _ := h₂
  have hd : 0 < dist D₁.center D₂.center := lt_of_le_of_lt (abs_nonneg _) h₁
  unfold crossingLeft crossingRight
  dsimp only
  have hcomm : dist D₂.center D₁.center = dist D₁.center D₂.center := dist_comm _ _
  rw [hcomm, halfChordSq_symm]
  set d := dist D₁.center D₂.center
  set u := (D₂.center - D₁.center) / (d : ℂ)
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hdu : D₂.center - D₁.center = (d : ℂ) * u := (mul_div_cancel₀ _ hd_ne).symm
  have hu' : (D₁.center - D₂.center) / (d : ℂ) = -u := by
    change (D₁.center - D₂.center) / (d : ℂ) = -((D₂.center - D₁.center) / (d : ℂ))
    rw [← neg_div, neg_sub]
  have ha_symm : radicalDist D₂.radius D₁.radius d = d - radicalDist D₁.radius D₂.radius d := by
    linarith [radicalDist_add_symm (r₁ := D₁.radius) (r₂ := D₂.radius) hd.ne']
  rw [hu', ha_symm]
  push_cast
  have hD2 : D₂.center = D₁.center + (d : ℂ) * u := by
    rw [← hdu]
    ring
  rw [hD2]
  ring

/-- Cardinality of `C₁ ∩ C₂` is exactly `2` for crossing circles. -/
theorem ncard_circle_inter_eq_two {D₁ D₂ : Disk}
    (h₁ : |D₁.radius - D₂.radius| < dist D₁.center D₂.center)
    (h₂ : dist D₁.center D₂.center < D₁.radius + D₂.radius) :
    (D₁.circle ∩ D₂.circle).ncard = 2 := by
  rw [circle_inter_eq_pair h₁ h₂, Set.ncard_pair (crossingLeft_ne_crossingRight h₁ h₂)]

end Reuleaux
