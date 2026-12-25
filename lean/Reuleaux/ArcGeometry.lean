import Reuleaux.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Arc Geometry, Span Tests, Midpoints, and the Arc Line Integral

Proves Items 6a and 7 (Paper Sects. 2.2–2.3, Eqs. (2)–(3), L189–225; `core.py:199–205, 402–440`):
* Exact vector-algebra identities connecting `cross`, `dot`, `star u * v`, and `arcAngle`.
* Uniform angle recovery `Δθ = arcAngle u' v' ∈ (0, 2π]` for both minor and reflex arcs, plus
  `u' × v' = r² sin Δθ` and `u' · v' = r² cos Δθ`.
* Correctness of the cross-product open-span test (`core.py:417–424`) for minor, reflex, and
  antipodal arcs.
* Correctness of the arc midpoint formula `o ± r (u' + v') / ‖u' + v'‖` (and antipodal `o + i u'`).
* Exact evaluation of Green's line integral `½ ∫ (x dy - y dx)` on any circular arc (Paper Eq. (2)).
-/

noncomputable section

open MeasureTheory Metric Set Real Complex

namespace Reuleaux

/-- `dot u v` is the real part of `star u * v`. -/
theorem dot_eq_re_conj_mul (u v : ℂ) : dot u v = (star u * v).re := by
  simp [dot, Complex.mul_re]

/-- `cross u v` is the imaginary part of `star u * v`. -/
theorem cross_eq_im_conj_mul (u v : ℂ) : cross u v = (star u * v).im := by
  simp [cross, Complex.mul_im]
  ring

/-- `star u * v = ⟨dot u v, cross u v⟩`. -/
theorem conj_mul_eq_mk (u v : ℂ) : star u * v = ⟨dot u v, cross u v⟩ := by
  apply Complex.ext <;> simp [dot, cross, Complex.mul_re, Complex.mul_im]
  ring

/-- Lagrange's identity in 2D: `(u × v)² + (u · v)² = ‖u‖² ‖v‖²`. -/
theorem cross_sq_add_dot_sq (u v : ℂ) :
    cross u v ^ 2 + dot u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  simp only [cross, dot, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Antisymmetry of the 2D cross product. -/
theorem cross_antisymm (u v : ℂ) : cross v u = -cross u v := by
  simp [cross]
  ring

/-- Symmetry of the 2D dot product. -/
theorem dot_symm (u v : ℂ) : dot v u = dot u v := by
  simp [dot]
  ring

/-- `arcAngle u v` always lies strictly above `0`. -/
theorem arcAngle_pos (u v : ℂ) : 0 < arcAngle u v := by
  unfold arcAngle atan2
  dsimp only
  have hlt : -Real.pi < Complex.arg ⟨dot u v, cross u v⟩ := Complex.neg_pi_lt_arg _
  split_ifs with h <;> linarith [Real.pi_pos]

/-- `arcAngle u v` never exceeds `2π`. -/
theorem arcAngle_le_two_pi (u v : ℂ) : arcAngle u v ≤ 2 * Real.pi := by
  unfold arcAngle atan2
  dsimp only
  have hle : Complex.arg ⟨dot u v, cross u v⟩ ≤ Real.pi := Complex.arg_le_pi _
  split_ifs with h <;> linarith [Real.pi_pos]

private lemma exp_I_mul_eq_cos_add_sin (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = ⟨Real.cos θ, Real.sin θ⟩ := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]

private lemma arg_exp_I_mul_of_mem_Ioc {θ : ℝ} (h0 : -Real.pi < θ) (h1 : θ ≤ Real.pi) :
    Complex.arg (Complex.exp (Complex.I * (θ : ℂ))) = θ := by
  rw [mul_comm, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨h0, h1⟩

/-- **Paper Eq. (3) (uniform for all arc lengths, minor and reflex)**:
for any `u ≠ 0` and `θ ∈ (0, 2π]`, `arcAngle u (u * e^{i θ}) = θ`. -/
theorem arcAngle_mul_exp {u : ℂ} (hu : u ≠ 0) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 2 * Real.pi) :
    arcAngle u (u * Complex.exp (Complex.I * (θ : ℂ))) = θ := by
  have hmul : star u * (u * Complex.exp (Complex.I * (θ : ℂ))) =
      ((Complex.normSq u : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [← mul_assoc]
    congr 1
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have hns_pos : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
  have harg : atan2 (cross u (u * Complex.exp (Complex.I * (θ : ℂ))))
      (dot u (u * Complex.exp (Complex.I * (θ : ℂ)))) =
      Complex.arg (Complex.exp (Complex.I * (θ : ℂ))) := by
    unfold atan2
    rw [← conj_mul_eq_mk, hmul, Complex.arg_ofReal_mul hns_pos]
  unfold arcAngle
  dsimp only
  rw [harg]
  by_cases hpi : θ ≤ Real.pi
  · rw [arg_exp_I_mul_of_mem_Ioc (by linarith [Real.pi_pos]) hpi, ite_eq_right (by linarith)]
  · push Not at hpi
    have heq : Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp (Complex.I * ((θ - 2 * Real.pi : ℝ) : ℂ)) := by
      have hsub : Complex.I * (θ : ℂ) =
          Complex.I * ((θ - 2 * Real.pi : ℝ) : ℂ) + 2 * ↑Real.pi * Complex.I := by
        push_cast; ring
      rw [hsub, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [heq, arg_exp_I_mul_of_mem_Ioc (by linarith) (by linarith), ite_eq_left (by linarith)]
    ring

private lemma sub_norm_of_mem_circle {D : Disk} {u : ℂ} (hu : u ∈ D.circle) :
    ‖u - D.center‖ = D.radius := by
  simpa [Disk.circle, Metric.mem_sphere, dist_eq_norm] using hu

private lemma sub_ne_zero_of_mem_circle {D : Disk} {u : ℂ} (hu : u ∈ D.circle) :
    u - D.center ≠ 0 := by
  intro h
  have := sub_norm_of_mem_circle hu
  rw [h, norm_zero] at this
  linarith [D.radius_pos]

private lemma exp_I_mul_arcAngle_eq_arg (u v : ℂ) :
    Complex.exp (Complex.I * (arcAngle u v : ℂ)) =
      Complex.exp ((Complex.arg (star u * v) : ℂ) * Complex.I) := by
  unfold arcAngle atan2
  dsimp only
  rw [← conj_mul_eq_mk]
  split_ifs
  · push_cast
    have : Complex.I * ((star u * v).arg + 2 * Real.pi) =
        (star u * v).arg * Complex.I + 2 * Real.pi * Complex.I := by ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · rw [mul_comm]

/-- Rotating `u - o` by `arcAngle (u - o) (v - o)` lands exactly on `v - o` for any `u, v ∈ C`. -/
theorem end_eq_of_mem_circle {D : Disk} {u v : ℂ} (hu : u ∈ D.circle) (hv : v ∈ D.circle) :
    v = D.center + (u - D.center) *
      Complex.exp (Complex.I * (arcAngle (u - D.center) (v - D.center) : ℂ)) := by
  set u' := u - D.center
  set v' := v - D.center
  have hu_norm : ‖u'‖ = D.radius := sub_norm_of_mem_circle hu
  have hv_norm : ‖v'‖ = D.radius := sub_norm_of_mem_circle hv
  have hr_pos : 0 < D.radius := D.radius_pos
  have hns : Complex.normSq u' = D.radius ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, hu_norm]
  have hz_norm : ‖star u' * v'‖ = D.radius ^ 2 := by
    rw [norm_mul, norm_star, hu_norm, hv_norm]; ring
  have hpolar : ((D.radius ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (arcAngle u' v' : ℂ)) = star u' * v' := by
    rw [exp_I_mul_arcAngle_eq_arg, ← hz_norm]
    exact Complex.norm_mul_exp_arg_mul_I (star u' * v')
  have hmul : ((D.radius ^ 2 : ℝ) : ℂ) * (u' * Complex.exp (Complex.I * (arcAngle u' v' : ℂ))) =
      ((D.radius ^ 2 : ℝ) : ℂ) * v' := by
    calc ((D.radius ^ 2 : ℝ) : ℂ) * (u' * Complex.exp (Complex.I * (arcAngle u' v' : ℂ)))
        = u' * (((D.radius ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (arcAngle u' v' : ℂ))) := by
            ring
      _ = u' * (star u' * v') := by rw [hpolar]
      _ = (u' * star u') * v' := by ring
      _ = ((Complex.normSq u' : ℝ) : ℂ) * v' := by rw [Complex.star_def, Complex.mul_conj]
      _ = ((D.radius ^ 2 : ℝ) : ℂ) * v' := by rw [hns]
  have hr2_ne : ((D.radius ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero 2 (ne_of_gt hr_pos))
  have hv_eq : u' * Complex.exp (Complex.I * (arcAngle u' v' : ℂ)) = v' :=
    mul_left_cancel₀ hr2_ne hmul
  rw [hv_eq]
  simp [v']

private lemma conj_mul_sub_eq_radius_sq_mul_exp {D : Disk} {u v : ℂ}
    (hu : u ∈ D.circle) (hv : v ∈ D.circle) :
    star (u - D.center) * (v - D.center) =
      ((D.radius ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (arcAngle (u - D.center) (v - D.center) : ℂ)) := by
  have hv_eq : v - D.center = (u - D.center) *
      Complex.exp (Complex.I * (arcAngle (u - D.center) (v - D.center) : ℂ)) := by
    have := end_eq_of_mem_circle hu hv
    linear_combination this
  have hns_u : star (u - D.center) * (u - D.center) = ((D.radius ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      sub_norm_of_mem_circle hu]
  conv_lhs => rw [hv_eq]
  rw [← mul_assoc, hns_u]

/-- **Sine identity** (Paper Sect. 2.3, L239; `core.py:483`): `u' × v' = r² sin Δθ`. -/
theorem cross_eq_radius_sq_mul_sin_arcAngle {D : Disk} {u v : ℂ}
    (hu : u ∈ D.circle) (hv : v ∈ D.circle) :
    cross (u - D.center) (v - D.center) =
      D.radius ^ 2 * Real.sin (arcAngle (u - D.center) (v - D.center)) := by
  rw [cross_eq_im_conj_mul, conj_mul_sub_eq_radius_sq_mul_exp hu hv, exp_I_mul_eq_cos_add_sin]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

/-- **Cosine identity**: `u' · v' = r² cos Δθ`. -/
theorem dot_eq_radius_sq_mul_cos_arcAngle {D : Disk} {u v : ℂ}
    (hu : u ∈ D.circle) (hv : v ∈ D.circle) :
    dot (u - D.center) (v - D.center) =
      D.radius ^ 2 * Real.cos (arcAngle (u - D.center) (v - D.center)) := by
  rw [dot_eq_re_conj_mul, conj_mul_sub_eq_radius_sq_mul_exp hu hv, exp_I_mul_eq_cos_add_sin]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Complementary arc angles between distinct points on a circle sum to `2π`. -/
theorem arcAngle_add_symm {D : Disk} {u v : ℂ} (hu : u ∈ D.circle) (hv : v ∈ D.circle)
    (huv : u ≠ v) :
    arcAngle (u - D.center) (v - D.center) +
      arcAngle (v - D.center) (u - D.center) = 2 * Real.pi := by
  set u' := u - D.center
  set v' := v - D.center
  set Δ₁ := arcAngle u' v'
  have h1_pos : 0 < Δ₁ := arcAngle_pos u' v'
  have h1_le : Δ₁ ≤ 2 * Real.pi := arcAngle_le_two_pi u' v'
  have hv_eq : v' = u' * Complex.exp (Complex.I * (Δ₁ : ℂ)) := by
    have := end_eq_of_mem_circle hu hv
    linear_combination this
  have h1_lt : Δ₁ < 2 * Real.pi := by
    refine lt_of_le_of_ne h1_le fun heq => huv ?_
    have : v' = u' := by
      rw [hv_eq, heq]
      push_cast
      rw [mul_comm Complex.I, Complex.exp_two_pi_mul_I, mul_one]
    linear_combination -this
  have hu_eq : u' = v' * Complex.exp (Complex.I * ((2 * Real.pi - Δ₁ : ℝ) : ℂ)) := by
    rw [hv_eq, mul_assoc, ← Complex.exp_add]
    have hexp : Complex.I * (Δ₁ : ℂ) + Complex.I * ((2 * Real.pi - Δ₁ : ℝ) : ℂ) =
        2 * Real.pi * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_two_pi_mul_I, mul_one]
  have h2 : arcAngle v' u' = 2 * Real.pi - Δ₁ := by
    rw [hu_eq]
    exact arcAngle_mul_exp (sub_ne_zero_of_mem_circle hv) (by linarith) (by linarith)
  linarith

private lemma mem_openCCWArc_iff_arcAngle_lt {D : Disk} {u v q : ℂ}
    (hu : u ∈ D.circle) (hq : q ∈ D.circle) :
    q ∈ openCCWArc D u v ↔
      arcAngle (u - D.center) (q - D.center) < arcAngle (u - D.center) (v - D.center) := by
  set u' := u - D.center
  set v' := v - D.center
  set q' := q - D.center
  have hu_ne : u' ≠ 0 := sub_ne_zero_of_mem_circle hu
  constructor
  · rintro ⟨θ, hθ0, hθ1, hq_eq⟩
    have hq'_eq : q' = u' * Complex.exp (Complex.I * (θ : ℂ)) := by
      linear_combination hq_eq
    have hφ : arcAngle u' q' = θ := by
      rw [hq'_eq]
      exact arcAngle_mul_exp hu_ne hθ0 (le_trans (le_of_lt hθ1) (arcAngle_le_two_pi u' v'))
    rw [hφ]; exact hθ1
  · intro hlt
    exact ⟨arcAngle u' q', arcAngle_pos u' q', hlt, end_eq_of_mem_circle hu hq⟩

private lemma cross_eq_radius_sq_mul_sin_sub {D : Disk} {u v q : ℂ}
    (hu : u ∈ D.circle) (hv : v ∈ D.circle) (hq : q ∈ D.circle) :
    cross (q - D.center) (v - D.center) =
      D.radius ^ 2 * Real.sin
        (arcAngle (u - D.center) (v - D.center) - arcAngle (u - D.center) (q - D.center)) := by
  set u' := u - D.center
  set v' := v - D.center
  set q' := q - D.center
  set Δ := arcAngle u' v'
  set φ := arcAngle u' q'
  have hv_eq : v' = u' * Complex.exp (Complex.I * (Δ : ℂ)) := by
    have := end_eq_of_mem_circle hu hv; linear_combination this
  have hq_eq : q' = u' * Complex.exp (Complex.I * (φ : ℂ)) := by
    have := end_eq_of_mem_circle hu hq; linear_combination this
  have hmul : star q' * v' =
      ((D.radius ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Δ - φ : ℝ) : ℂ)) := by
    rw [hq_eq, hv_eq, star_mul']
    have hexp : star (Complex.exp (Complex.I * (φ : ℂ))) *
        Complex.exp (Complex.I * (Δ : ℂ)) = Complex.exp (Complex.I * ((Δ - φ : ℝ) : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      rw [← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    have hns : star u' * u' = ((D.radius ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        sub_norm_of_mem_circle hu]
    calc star u' * star (Complex.exp (Complex.I * (φ : ℂ))) *
            (u' * Complex.exp (Complex.I * (Δ : ℂ)))
        = (star u' * u') * (star (Complex.exp (Complex.I * (φ : ℂ))) *
            Complex.exp (Complex.I * (Δ : ℂ))) := by ring
      _ = ((D.radius ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Δ - φ : ℝ) : ℂ)) := by
            rw [hns, hexp]
  rw [cross_eq_im_conj_mul, hmul, exp_I_mul_eq_cos_add_sin]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

private lemma sin_pos_of_mem_Ioo {x : ℝ} (h0 : 0 < x) (h1 : x < Real.pi) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi h0 h1

private lemma sin_nonpos_of_mem_Icc {x : ℝ} (h0 : Real.pi ≤ x) (h1 : x ≤ 2 * Real.pi) :
    Real.sin x ≤ 0 := by
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := x - Real.pi) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at this
  linarith

private lemma sin_neg_of_mem_Ioo {x : ℝ} (h0 : Real.pi < x) (h1 : x < 2 * Real.pi) :
    Real.sin x < 0 := by
  have := Real.sin_pos_of_pos_of_lt_pi (x := x - Real.pi) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at this
  linarith

private lemma sin_nonpos_of_mem_Icc_neg {x : ℝ} (h0 : -Real.pi ≤ x) (h1 : x ≤ 0) :
    Real.sin x ≤ 0 := by
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -x) (by linarith) (by linarith)
  rw [Real.sin_neg] at this
  linarith

/-- **Cross-product span test, minor arc (`u' × v' > 0`, `core.py:418`)**:
a point `q ∈ C` lies in the open CCW arc from `u` to `v` iff `u' × q' > 0` and `q' × v' > 0`. -/
theorem mem_openCCWArc_iff_minor {D : Disk} {u v q : ℂ}
    (hu : u ∈ D.circle) (hv : v ∈ D.circle) (hq : q ∈ D.circle)
    (hshort : 0 < cross (u - D.center) (v - D.center)) :
    q ∈ openCCWArc D u v ↔
      0 < cross (u - D.center) (q - D.center) ∧ 0 < cross (q - D.center) (v - D.center) := by
  set u' := u - D.center
  set v' := v - D.center
  set q' := q - D.center
  set Δ := arcAngle u' v'
  set φ := arcAngle u' q'
  have hr2 : 0 < D.radius ^ 2 := sq_pos_of_pos D.radius_pos
  have hΔ_pos : 0 < Δ := arcAngle_pos u' v'
  have hΔ_le : Δ ≤ 2 * Real.pi := arcAngle_le_two_pi u' v'
  have hφ_pos : 0 < φ := arcAngle_pos u' q'
  have hφ_le : φ ≤ 2 * Real.pi := arcAngle_le_two_pi u' q'
  have hsinΔ : 0 < Real.sin Δ := by
    rw [cross_eq_radius_sq_mul_sin_arcAngle hu hv] at hshort
    exact (mul_pos_iff_of_pos_left hr2).mp hshort
  have hΔ_lt : Δ < Real.pi := by
    by_contra h
    push Not at h
    linarith [sin_nonpos_of_mem_Icc h hΔ_le]
  rw [mem_openCCWArc_iff_arcAngle_lt hu hq,
    cross_eq_radius_sq_mul_sin_arcAngle hu hq,
    cross_eq_radius_sq_mul_sin_sub hu hv hq,
    mul_pos_iff_of_pos_left hr2, mul_pos_iff_of_pos_left hr2]
  constructor
  · intro hlt
    exact ⟨sin_pos_of_mem_Ioo hφ_pos (by linarith), sin_pos_of_mem_Ioo (by linarith) (by linarith)⟩
  · rintro ⟨hsφ, hsd⟩
    have hφ_lt_pi : φ < Real.pi := by
      by_contra h
      push Not at h
      linarith [sin_nonpos_of_mem_Icc h hφ_le]
    by_contra h
    push Not at h
    linarith [sin_nonpos_of_mem_Icc_neg (x := Δ - φ) (by linarith) (by linarith)]

/-- **Cross-product span test, reflex arc (`u' × v' < 0`, `core.py:422`)**:
for `q ∈ C \ {u, v}`, `q` lies in the open CCW arc from `u` to `v` iff
`¬(v' × q' > 0 ∧ q' × u' > 0)`. -/
theorem mem_openCCWArc_iff_reflex {D : Disk} {u v q : ℂ}
    (hu : u ∈ D.circle) (hv : v ∈ D.circle) (hq : q ∈ D.circle)
    (hqu : q ≠ u) (hqv : q ≠ v)
    (hreflex : cross (u - D.center) (v - D.center) < 0) :
    q ∈ openCCWArc D u v ↔
      ¬(0 < cross (v - D.center) (q - D.center) ∧ 0 < cross (q - D.center) (u - D.center)) := by
  have hshort_rev : 0 < cross (v - D.center) (u - D.center) := by
    rw [cross_antisymm]; linarith
  rw [← mem_openCCWArc_iff_minor hv hu hq hshort_rev]
  set u' := u - D.center
  set v' := v - D.center
  set q' := q - D.center
  set Δ := arcAngle u' v'
  set φ := arcAngle u' q'
  have hΔ_pos : 0 < Δ := arcAngle_pos u' v'
  have hΔ_le : Δ ≤ 2 * Real.pi := arcAngle_le_two_pi u' v'
  have hφ_pos : 0 < φ := arcAngle_pos u' q'
  have hφ_le : φ ≤ 2 * Real.pi := arcAngle_le_two_pi u' q'
  have hφ_ne_2pi : φ ≠ 2 * Real.pi := by
    intro heq
    apply hqu
    have := end_eq_of_mem_circle hu hq
    rw [show arcAngle u' q' = 2 * Real.pi from heq] at this
    push_cast at this
    rw [mul_comm Complex.I, Complex.exp_two_pi_mul_I, mul_one] at this
    linear_combination this
  have hφ_lt_2pi : φ < 2 * Real.pi := lt_of_le_of_ne hφ_le hφ_ne_2pi
  have hφ_ne_Δ : φ ≠ Δ := by
    intro heq
    apply hqv
    have h1 := end_eq_of_mem_circle hu hq
    have h2 := end_eq_of_mem_circle hu hv
    rw [show arcAngle u' q' = Δ from heq] at h1
    linear_combination h1 - h2
  have huv : u ≠ v := by
    intro heq; subst heq
    have : cross u' u' = 0 := by simp [cross]; ring
    linarith
  have hΔ_lt_2pi : Δ < 2 * Real.pi := by
    have h := arcAngle_add_symm hu hv huv
    linarith [arcAngle_pos v' u']
  have hv_eq : v' = u' * Complex.exp (Complex.I * (Δ : ℂ)) := by
    have := end_eq_of_mem_circle hu hv; linear_combination this
  have hq_eq : q' = u' * Complex.exp (Complex.I * (φ : ℂ)) := by
    have := end_eq_of_mem_circle hu hq; linear_combination this
  have hsum_vu : Δ + arcAngle v' u' = 2 * Real.pi := arcAngle_add_symm hu hv huv
  rw [mem_openCCWArc_iff_arcAngle_lt hu hq, mem_openCCWArc_iff_arcAngle_lt hv hq]
  have hv_ne : v' ≠ 0 := sub_ne_zero_of_mem_circle hv
  constructor
  · intro hlt
    have hvq : arcAngle v' q' = φ - Δ + 2 * Real.pi := by
      have : q' = v' * Complex.exp (Complex.I * ((φ - Δ + 2 * Real.pi : ℝ) : ℂ)) := by
        rw [hv_eq, hq_eq, mul_assoc, ← Complex.exp_add]
        have hexp : Complex.I * (Δ : ℂ) + Complex.I * ((φ - Δ + 2 * Real.pi : ℝ) : ℂ) =
            Complex.I * (φ : ℂ) + 2 * Real.pi * Complex.I := by push_cast; ring
        rw [hexp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [this]
      exact arcAngle_mul_exp hv_ne (by linarith) (by linarith)
    linarith
  · intro hnot
    by_contra h
    push Not at h
    have hgt : Δ < φ := lt_of_le_of_ne h hφ_ne_Δ.symm
    have hvq : arcAngle v' q' = φ - Δ := by
      have : q' = v' * Complex.exp (Complex.I * ((φ - Δ : ℝ) : ℂ)) := by
        rw [hv_eq, hq_eq, mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [this]
      exact arcAngle_mul_exp hv_ne (by linarith) (by linarith)
    exact hnot (by linarith)

/-- **Cross-product span test, antipodal arc (`u' + v' = 0`, `Δθ = π`)**:
`q ∈ openCCWArc D u v ↔ 0 < u' × q'`. -/
theorem mem_openCCWArc_iff_antipodal {D : Disk} {u v q : ℂ}
    (hu : u ∈ D.circle) (hv : v ∈ D.circle) (hq : q ∈ D.circle)
    (hant : (u - D.center) + (v - D.center) = 0) :
    q ∈ openCCWArc D u v ↔ 0 < cross (u - D.center) (q - D.center) := by
  have _ := hv
  set u' := u - D.center
  set v' := v - D.center
  set q' := q - D.center
  have hΔ : arcAngle u' v' = Real.pi := by
    have hv_eq : v' = u' * Complex.exp (Complex.I * (Real.pi : ℂ)) := by
      rw [mul_comm Complex.I, Complex.exp_pi_mul_I]
      linear_combination hant
    rw [hv_eq]
    exact arcAngle_mul_exp (sub_ne_zero_of_mem_circle hu) Real.pi_pos (by linarith [Real.pi_pos])
  rw [mem_openCCWArc_iff_arcAngle_lt hu hq, hΔ,
    cross_eq_radius_sq_mul_sin_arcAngle hu hq,
    mul_pos_iff_of_pos_left (sq_pos_of_pos D.radius_pos)]
  set φ := arcAngle u' q'
  have hφ_pos : 0 < φ := arcAngle_pos u' q'
  have hφ_le : φ ≤ 2 * Real.pi := arcAngle_le_two_pi u' q'
  constructor
  · exact fun h => sin_pos_of_mem_Ioo hφ_pos h
  · intro hs
    by_contra h
    push Not at h
    linarith [sin_nonpos_of_mem_Icc h hφ_le]

/-- **Arc midpoint formula** (Paper Sect. 2.2, L198–200; `core.py:428–439`):
`arcMidpoint D u v` equals the exact point at half the central angle `Δθ / 2`. -/
theorem arcMidpoint_eq_half_angle {D : Disk} {u v : ℂ}
    (hu : u ∈ D.circle) (hv : v ∈ D.circle) (huv : u ≠ v) :
    arcMidpoint D u v =
      D.center + (u - D.center) *
        Complex.exp (Complex.I * ((arcAngle (u - D.center) (v - D.center) / 2 : ℝ) : ℂ)) := by
  set u' := u - D.center
  set v' := v - D.center
  set Δ := arcAngle u' v'
  set h := Δ / 2
  have hh_eq_def : h = Δ / 2 := rfl
  have hΔ_pos : 0 < Δ := arcAngle_pos u' v'
  have hΔ_lt : Δ < 2 * Real.pi := by
    linarith [arcAngle_add_symm hu hv huv, arcAngle_pos v' u']
  have hh_pos : 0 < h := by linarith
  have hh_lt : h < Real.pi := by linarith
  have hv_eq : v' = u' * Complex.exp (Complex.I * (Δ : ℂ)) := by
    have := end_eq_of_mem_circle hu hv; linear_combination this
  have hsum : u' + v' =
      ((2 * Real.cos h : ℝ) : ℂ) * (u' * Complex.exp (Complex.I * (h : ℂ))) := by
    rw [hv_eq]
    have hexp_pos : Complex.exp (Complex.I * (Δ : ℂ)) =
        Complex.exp (Complex.I * (h : ℂ)) * Complex.exp (Complex.I * (h : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; simp only [h]; push_cast; ring
    have h1 : (1 : ℂ) =
        Complex.exp (Complex.I * (h : ℂ)) * Complex.exp (-(Complex.I * (h : ℂ))) := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hcos : Complex.exp (-(Complex.I * (h : ℂ))) + Complex.exp (Complex.I * (h : ℂ)) =
        ((2 * Real.cos h : ℝ) : ℂ) := by
      rw [show -(Complex.I * (h : ℂ)) = Complex.I * ((-h : ℝ) : ℂ) by push_cast; ring]
      rw [exp_I_mul_eq_cos_add_sin, exp_I_mul_eq_cos_add_sin]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Real.cos_neg]; ring
      · simp only [Complex.add_im, Complex.ofReal_im, Real.sin_neg]; ring
    calc u' + u' * Complex.exp (Complex.I * (Δ : ℂ))
        = u' * (1 + Complex.exp (Complex.I * (Δ : ℂ))) := by ring
      _ = u' * (Complex.exp (Complex.I * (h : ℂ)) * Complex.exp (-(Complex.I * (h : ℂ))) +
            Complex.exp (Complex.I * (h : ℂ)) * Complex.exp (Complex.I * (h : ℂ))) := by
              rw [h1, hexp_pos]
      _ = (Complex.exp (-(Complex.I * (h : ℂ))) + Complex.exp (Complex.I * (h : ℂ))) *
            (u' * Complex.exp (Complex.I * (h : ℂ))) := by ring
      _ = ((2 * Real.cos h : ℝ) : ℂ) * (u' * Complex.exp (Complex.I * (h : ℂ))) := by
            rw [hcos]
  have hmid_norm : ‖u' * Complex.exp (Complex.I * (h : ℂ))‖ = D.radius := by
    rw [norm_mul, sub_norm_of_mem_circle hu, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw_norm : ‖u' + v'‖ = 2 * |Real.cos h| * D.radius := by
    rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), hmid_norm]
  have hcross : cross u' v' = D.radius ^ 2 * Real.sin Δ :=
    cross_eq_radius_sq_mul_sin_arcAngle hu hv
  have hr_pos : 0 < D.radius := D.radius_pos
  have hr2_pos : 0 < D.radius ^ 2 := sq_pos_of_pos hr_pos
  unfold arcMidpoint
  dsimp only
  change (if u' + v' = 0 then D.center + Complex.I * u'
    else D.center + (((if 0 < cross u' v' then (1 : ℝ) else -1) * D.radius / ‖u' + v'‖ : ℝ) : ℂ) *
      (u' + v')) = D.center + u' * Complex.exp (Complex.I * (h : ℂ))
  rcases lt_trichotomy (Real.cos h) 0 with hneg | hzero | hpos
  · have hcos_ne : Real.cos h ≠ 0 := ne_of_lt hneg
    have hwnz : u' + v' ≠ 0 := by
      intro hz; rw [hz, norm_zero] at hw_norm
      have : 0 < 2 * |Real.cos h| * D.radius := by positivity
      linarith
    have hgt_pi : Real.pi < Δ := by
      by_contra hle; push Not at hle
      have := Real.cos_nonneg_of_mem_Icc (x := h) ⟨by linarith, by linarith⟩
      linarith
    have hnc : ¬ 0 < cross u' v' := by
      rw [hcross]; linarith [mul_neg_of_pos_of_neg hr2_pos (sin_neg_of_mem_Ioo hgt_pi hΔ_lt)]
    rw [ite_eq_right hwnz, ite_eq_right hnc, hw_norm, hsum, abs_of_neg hneg, ← mul_assoc]
    congr 1
    have hcoef : (-1 * D.radius / (2 * -Real.cos h * D.radius) : ℝ) * (2 * Real.cos h) = 1 := by
      have hr_ne : D.radius ≠ 0 := ne_of_gt hr_pos
      field_simp
    have hcast : ((-1 * D.radius / (2 * -Real.cos h * D.radius) : ℝ) : ℂ) *
        ((2 * Real.cos h : ℝ) : ℂ) = 1 := by exact_mod_cast hcoef
    rw [hcast, one_mul]
  · have hh_eq : h = Real.pi / 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hg
      · linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith, hl⟩]
      · have : Real.cos h < 0 := by
          have := Real.cos_pos_of_mem_Ioo (x := Real.pi - h) ⟨by linarith, by linarith⟩
          rw [Real.cos_pi_sub] at this; linarith
        linarith
    have hwz : u' + v' = 0 := by rw [hsum, hzero]; simp
    rw [ite_eq_left hwz, hh_eq]
    congr 1
    have : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [exp_I_mul_eq_cos_add_sin]
      apply Complex.ext <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [this]; ring
  · have hwnz : u' + v' ≠ 0 := by
      intro hz; rw [hz, norm_zero] at hw_norm
      have : 0 < 2 * |Real.cos h| * D.radius := by positivity
      linarith
    have hlt_pi : Δ < Real.pi := by
      by_contra hge; push Not at hge
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := h) (by linarith) (by linarith)
      linarith
    have hc : 0 < cross u' v' := by
      rw [hcross]; exact mul_pos hr2_pos (sin_pos_of_mem_Ioo hΔ_pos hlt_pi)
    rw [ite_eq_right hwnz, ite_eq_left hc, hw_norm, hsum, abs_of_pos hpos, ← mul_assoc]
    congr 1
    have hcoef : (1 * D.radius / (2 * Real.cos h * D.radius) : ℝ) * (2 * Real.cos h) = 1 := by
      have hr_ne : D.radius ≠ 0 := ne_of_gt hr_pos
      have hcos_ne : Real.cos h ≠ 0 := ne_of_gt hpos
      field_simp
    have hcast : ((1 * D.radius / (2 * Real.cos h * D.radius) : ℝ) : ℂ) *
        ((2 * Real.cos h : ℝ) : ℂ) = 1 := by exact_mod_cast hcoef
    rw [hcast, one_mul]

/-- The arc midpoint lies strictly inside the open CCW arc from `u` to `v`. -/
theorem arcMidpoint_mem_openCCWArc {D : Disk} {u v : ℂ}
    (hu : u ∈ D.circle) (hv : v ∈ D.circle) (huv : u ≠ v) :
    arcMidpoint D u v ∈ openCCWArc D u v := by
  have hΔ_pos : 0 < arcAngle (u - D.center) (v - D.center) := arcAngle_pos _ _
  exact ⟨arcAngle (u - D.center) (v - D.center) / 2, by linarith, by linarith,
    arcMidpoint_eq_half_angle hu hv huv⟩

private lemma circlePt_eq_cos_sin (D : Disk) (t : ℝ) :
    circlePt D t =
      D.center + (D.radius : ℂ) * ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) := by
  rw [circlePt, exp_I_mul_eq_cos_add_sin]
  congr 2
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]

private lemma hasDerivAt_circlePt_affine (D : Disk) (a b s : ℝ) :
    HasDerivAt (fun x : ℝ => circlePt D (a + x * b))
      ((b : ℂ) * ((D.radius : ℂ) *
        (Complex.I * Complex.exp (Complex.I * ((a + s * b : ℝ) : ℂ))))) s := by
  have hfun : (fun x : ℝ => circlePt D (a + x * b)) =
      fun x : ℝ => D.center + (D.radius : ℂ) *
        ((Real.cos (a + x * b) : ℂ) + (Real.sin (a + x * b) : ℂ) * Complex.I) := by
    ext x; exact circlePt_eq_cos_sin D (a + x * b)
  rw [hfun]
  have hlin : HasDerivAt (fun x : ℝ => a + x * b) b s := by
    simpa using (HasDerivAt.mul_const (hasDerivAt_id s) b).const_add a
  have hcos_r : HasDerivAt (Real.cos ∘ fun x : ℝ => a + x * b) (-Real.sin (a + s * b) * b) s :=
    (Real.hasDerivAt_cos (a + s * b)).comp s hlin
  have hsin_r : HasDerivAt (Real.sin ∘ fun x : ℝ => a + x * b) (Real.cos (a + s * b) * b) s :=
    (Real.hasDerivAt_sin (a + s * b)).comp s hlin
  have hcos : HasDerivAt (fun x : ℝ => (Real.cos (a + x * b) : ℂ))
      ((-Real.sin (a + s * b) * b : ℝ) : ℂ) s := hcos_r.ofReal_comp
  have hsin : HasDerivAt (fun x : ℝ => (Real.sin (a + x * b) : ℂ))
      ((Real.cos (a + s * b) * b : ℝ) : ℂ) s := hsin_r.ofReal_comp
  have hcomb : HasDerivAt
      (fun x : ℝ => D.center + (D.radius : ℂ) *
        ((Real.cos (a + x * b) : ℂ) + (Real.sin (a + x * b) : ℂ) * Complex.I))
      ((D.radius : ℂ) *
        (((-Real.sin (a + s * b) * b : ℝ) : ℂ) +
          ((Real.cos (a + s * b) * b : ℝ) : ℂ) * Complex.I)) s :=
    (HasDerivAt.const_mul (D.radius : ℂ)
      (hcos.add (HasDerivAt.mul_const hsin Complex.I))).const_add D.center
  convert hcomb using 1
  rw [exp_I_mul_eq_cos_add_sin]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add] <;>
    ring

private lemma hasDerivAt_circlePt (D : Disk) (t : ℝ) :
    HasDerivAt (circlePt D) ((D.radius : ℂ) * (Complex.I * Complex.exp (Complex.I * (t : ℂ)))) t :=
  by
  have h := hasDerivAt_circlePt_affine D 0 1 t
  simpa using h

private lemma circlePt_integrand_eq (D : Disk) (t : ℝ) :
    (circlePt D t).re * (deriv (circlePt D) t).im -
      (circlePt D t).im * (deriv (circlePt D) t).re =
    D.radius ^ 2 + D.center.re * D.radius * Real.cos t + D.center.im * D.radius * Real.sin t := by
  rw [(hasDerivAt_circlePt D t).deriv]
  simp only [circlePt, exp_I_mul_eq_cos_add_sin, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  nlinarith [Real.sin_sq_add_cos_sq t]

private def arcAntideriv (D : Disk) (t : ℝ) : ℝ :=
  D.radius ^ 2 * t + D.center.re * D.radius * Real.sin t - D.center.im * D.radius * Real.cos t

private lemma hasDerivAt_arcAntideriv (D : Disk) (t : ℝ) :
    HasDerivAt (arcAntideriv D)
      (D.radius ^ 2 + D.center.re * D.radius * Real.cos t +
        D.center.im * D.radius * Real.sin t) t := by
  unfold arcAntideriv
  have h1 : HasDerivAt (fun s : ℝ => D.radius ^ 2 * s) (D.radius ^ 2) t := by
    simpa using HasDerivAt.const_mul (D.radius ^ 2) (hasDerivAt_id t)
  have h2 : HasDerivAt (fun s : ℝ => D.center.re * D.radius * Real.sin s)
      (D.center.re * D.radius * Real.cos t) t :=
    HasDerivAt.const_mul (D.center.re * D.radius) (Real.hasDerivAt_sin t)
  have h3 : HasDerivAt (fun s : ℝ => D.center.im * D.radius * Real.cos s)
      (D.center.im * D.radius * (-Real.sin t)) t :=
    HasDerivAt.const_mul (D.center.im * D.radius) (Real.hasDerivAt_cos t)
  convert (h1.add h2).sub h3 using 1
  ring

private lemma circlePt_re (D : Disk) (t : ℝ) :
    (circlePt D t).re = D.center.re + D.radius * Real.cos t := by
  simp [circlePt, exp_I_mul_eq_cos_add_sin, Complex.mul_re]

private lemma circlePt_im (D : Disk) (t : ℝ) :
    (circlePt D t).im = D.center.im + D.radius * Real.sin t := by
  simp [circlePt, exp_I_mul_eq_cos_add_sin, Complex.mul_im]

/-- **Paper Eq. (2) (arc Green line integral)**:
for any circle `D` and angle interval `[α, α + Δθ]`,
`½ ∫_α^{α+Δθ} (x y' - y x') dt = ½ [r² Δθ + o_x (v_y - u_y) - o_y (v_x - u_x)]`. -/
theorem arc_line_integral_eq_arcGreenTerm (D : Disk) (α Δθ : ℝ) :
    (1 / 2 : ℝ) * ∫ t in α..(α + Δθ),
      ((circlePt D t).re * (deriv (circlePt D) t).im -
       (circlePt D t).im * (deriv (circlePt D) t).re) =
    arcGreenTerm D (circlePt D α) (circlePt D (α + Δθ)) Δθ := by
  have heq : (fun t : ℝ =>
      (circlePt D t).re * (deriv (circlePt D) t).im -
      (circlePt D t).im * (deriv (circlePt D) t).re) =
      (fun t : ℝ =>
        D.radius ^ 2 + D.center.re * D.radius * Real.cos t +
        D.center.im * D.radius * Real.sin t) := by
    ext t; exact circlePt_integrand_eq D t
  rw [heq]
  have hcont : Continuous (fun t : ℝ =>
      D.radius ^ 2 + D.center.re * D.radius * Real.cos t +
      D.center.im * D.radius * Real.sin t) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_arcAntideriv D t) (hcont.intervalIntegrable α (α + Δθ))]
  simp only [arcAntideriv, arcGreenTerm, circlePt_re, circlePt_im]
  ring

/-- **Paper Eq. (2) for `BoundaryArc.eval`** on `[0, 1]`:
the Green area circulation along `A.eval` equals `arcGreenTerm`. -/
theorem boundaryArc_eval_signedArea_eq {D : Fin 3 → Disk} (A : BoundaryArc D) :
    (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
      ((A.eval s).re * (deriv A.eval s).im - (A.eval s).im * (deriv A.eval s).re) =
    arcGreenTerm (D A.idx) A.startPt A.endPt A.angle := by
  set d := D A.idx
  set u' := A.startPt - d.center
  set α := u'.arg
  have hu_eq : u' = (d.radius : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := by
    rw [← sub_norm_of_mem_circle A.start_on, mul_comm Complex.I]
    exact (Complex.norm_mul_exp_arg_mul_I u').symm
  have heval_eq : A.eval = fun s : ℝ => circlePt d (α + s * A.angle) := by
    ext s
    simp only [BoundaryArc.eval, circlePt]
    change d.center + u' * Complex.exp (Complex.I * ((s * A.angle : ℝ) : ℂ)) =
      d.center + (d.radius : ℂ) * Complex.exp (Complex.I * ((α + s * A.angle : ℝ) : ℂ))
    rw [hu_eq, mul_assoc, ← Complex.exp_add]
    congr 3; push_cast; ring
  have hstart_eq : A.startPt = circlePt d α := by
    have := congr_fun heval_eq 0
    simp only [BoundaryArc.eval, zero_mul, add_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one] at this
    linear_combination this
  have hend_eq : A.endPt = circlePt d (α + A.angle) := by
    have := congr_fun heval_eq 1
    simp only [BoundaryArc.eval, one_mul] at this
    rw [A.end_eq]; exact this
  have hderiv : ∀ s : ℝ, deriv A.eval s = (A.angle : ℂ) * deriv (circlePt d) (α + s * A.angle) := by
    intro s
    rw [heval_eq, (hasDerivAt_circlePt_affine d α A.angle s).deriv,
      (hasDerivAt_circlePt d (α + s * A.angle)).deriv]
  have hint_eq : ∀ s : ℝ,
      (A.eval s).re * (deriv A.eval s).im - (A.eval s).im * (deriv A.eval s).re =
      A.angle *
        (d.radius ^ 2 + d.center.re * d.radius * Real.cos (α + s * A.angle) +
         d.center.im * d.radius * Real.sin (α + s * A.angle)) := by
    intro s
    rw [hderiv s, congr_fun heval_eq s]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    rw [← circlePt_integrand_eq d (α + s * A.angle)]
    ring
  rw [intervalIntegral.integral_congr (fun s _ => hint_eq s)]
  have hanti : ∀ s : ℝ, HasDerivAt (fun x : ℝ => arcAntideriv d (α + x * A.angle))
      (A.angle *
        (d.radius ^ 2 + d.center.re * d.radius * Real.cos (α + s * A.angle) +
         d.center.im * d.radius * Real.sin (α + s * A.angle))) s := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ => α + x * A.angle) A.angle s := by
      simpa using (HasDerivAt.mul_const (hasDerivAt_id s) A.angle).const_add α
    have hc : HasDerivAt (arcAntideriv d ∘ fun x : ℝ => α + x * A.angle)
        ((d.radius ^ 2 + d.center.re * d.radius * Real.cos (α + s * A.angle) +
          d.center.im * d.radius * Real.sin (α + s * A.angle)) * A.angle) s :=
      (hasDerivAt_arcAntideriv d (α + s * A.angle)).comp s hlin
    rw [mul_comm] at hc
    exact hc
  have hcont : Continuous (fun s : ℝ => A.angle *
      (d.radius ^ 2 + d.center.re * d.radius * Real.cos (α + s * A.angle) +
       d.center.im * d.radius * Real.sin (α + s * A.angle))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hanti s) (hcont.intervalIntegrable 0 1)]
  simp only [zero_mul, add_zero, one_mul, hstart_eq, hend_eq, arcAntideriv, arcGreenTerm,
    circlePt_re, circlePt_im]
  ring

end Reuleaux
