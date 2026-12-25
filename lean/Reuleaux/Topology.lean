import Reuleaux.Defs
import Reuleaux.Prelim
import Reuleaux.Crossings
import Reuleaux.ArcGeometry
import TauCeti.Analysis.Complex.PlaneSeparation.Convex
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Topology of Three-Disc Overlaps: The Main Proposition (`V ∈ {0, 2, 3, 4}` and Five Topologies)

Proves Item 5 (Paper Sect. 2.1, Proposition, L145–171):
* `R = D₀ ∩ D₁ ∩ D₂` is compact and convex; whenever `interior R` is nonempty, `frontier R` is a
  Jordan curve with `filledHull (frontier R) = R` (via TauCeti's
  `isJordanCurve_frontier_of_convex` and `Convex.filledHull_frontier`).
* **Jordan / filled-hull covering lemma**: if `D_j ∩ D_k` is nonempty and `C_i ⊆ D_j ∪ D_k`, then
  `D_i ⊆ D_j ∪ D_k`, whence no crossing of `C_j` and `C_k` can lie in `interior D_i`.
* Each `C_i ∩ D_j` is a proper closed CCW arc between the two crossings `C_i ∩ C_j`; hence
  `C_i ∩ D_j ∩ D_k` consists of `a_i ≤ 2` disjoint non-degenerate arcs, with `a_i = 2` iff
  `C_i ⊆ D_j ∪ D_k`.
* Double-counting arc endpoints gives `2 a_i = v_{ij} + v_{ik}` and `V = a₀ + a₁ + a₂`, which
  forces `V ∈ {0, 2, 3, 4}` and classifies every reduced non-degenerate overlap into the exact
  topologies: empty (`V = 0`), lens (`V = 2`), circular triangle (`V = 3`), and circular
  quadrilateral (`V = 4`, all four vertices on one circle).
* Together with the full-disc outcome of containment reduction, this yields the five topologies.
-/

noncomputable section

open Metric Set Real TauCeti

namespace Reuleaux

/-! ### Basic private helpers -/

private lemma exp_I_mul_eq (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = ⟨Real.cos θ, Real.sin θ⟩ := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]

private lemma norm_sub_sq_eq (z c : ℂ) :
    ‖z - c‖ ^ 2 = (z - c).re ^ 2 + (z - c).im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma dot_self_eq_norm_sq (w : ℂ) : dot w w = ‖w‖ ^ 2 := by
  simp only [dot, Complex.sq_norm, Complex.normSq_apply]

private lemma norm_add_sq_eq (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * dot u v + ‖v‖ ^ 2 := by
  simp only [dot, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  ring

private lemma unit_sum_norm_sq {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    2 * dot u (u + v) = ‖u + v‖ ^ 2 := by
  have h1 := norm_add_sq_eq u v
  rw [hu, hv] at h1
  have h2 : dot u (u + v) = 1 + dot u v := by
    have : dot u (u + v) = dot u u + dot u v := by simp [dot]; ring
    rw [this, dot_self_eq_norm_sq, hu, one_pow]
  linarith

private lemma crossing_unit_sum_ne_zero {Dⱼ Dₖ : Disk}
    (h₂ : dist Dⱼ.center Dₖ.center < Dⱼ.radius + Dₖ.radius)
    {q : ℂ} (hqj : q ∈ Dⱼ.circle) (hqk : q ∈ Dₖ.circle) :
    (q - Dⱼ.center) / (Dⱼ.radius : ℂ) + (q - Dₖ.center) / (Dₖ.radius : ℂ) ≠ 0 := by
  intro hw0
  have hqj_n : ‖q - Dⱼ.center‖ = Dⱼ.radius := by
    simpa [Disk.circle, Metric.mem_sphere, dist_eq_norm] using hqj
  have hqk_n : ‖q - Dₖ.center‖ = Dₖ.radius := by
    simpa [Disk.circle, Metric.mem_sphere, dist_eq_norm] using hqk
  have hrj : (Dⱼ.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Dⱼ.radius_pos.ne'
  have hrk : (Dₖ.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Dₖ.radius_pos.ne'
  have hrel : (q - Dₖ.center) / (Dₖ.radius : ℂ) = -((q - Dⱼ.center) / (Dⱼ.radius : ℂ)) :=
    eq_neg_of_add_eq_zero_right hw0
  have hqk_eq : q - Dₖ.center =
      -(((Dₖ.radius / Dⱼ.radius : ℝ) : ℂ) * (q - Dⱼ.center)) := by
    have := congrArg (· * (Dₖ.radius : ℂ)) hrel
    simp only [div_mul_cancel₀ _ hrk] at this
    rw [this]
    push_cast
    ring
  have hdiff : Dₖ.center - Dⱼ.center =
      (((1 + Dₖ.radius / Dⱼ.radius : ℝ) : ℂ) * (q - Dⱼ.center)) := by
    have : Dₖ.center - Dⱼ.center = (q - Dⱼ.center) - (q - Dₖ.center) := by ring
    rw [this, hqk_eq]
    push_cast
    ring
  have hdist : dist Dⱼ.center Dₖ.center = Dⱼ.radius + Dₖ.radius := by
    have hnn : 0 ≤ 1 + Dₖ.radius / Dⱼ.radius :=
      add_nonneg zero_le_one (div_pos Dₖ.radius_pos Dⱼ.radius_pos).le
    rw [dist_comm, Complex.dist_eq, hdiff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hnn, hqj_n]
    field_simp [Dⱼ.radius_pos.ne']
  linarith

private lemma crossing_shift_norm_sq {D : Disk} {q w : ℂ} (hq : q ∈ D.circle)
    (hdot : 2 * dot ((q - D.center) / (D.radius : ℂ)) w = ‖w‖ ^ 2) (s : ℝ) :
    ‖(q + (s : ℂ) * w) - D.center‖ ^ 2 =
      D.radius ^ 2 + s * D.radius * ‖w‖ ^ 2 + s ^ 2 * ‖w‖ ^ 2 := by
  have hqn : ‖q - D.center‖ = D.radius := by
    simpa [Disk.circle, Metric.mem_sphere, dist_eq_norm] using hq
  have hr : (D.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.radius_pos.ne'
  have hq_eq : q - D.center = (D.radius : ℂ) * ((q - D.center) / (D.radius : ℂ)) :=
    (mul_div_cancel₀ _ hr).symm
  have hrew : (q + (s : ℂ) * w) - D.center = (q - D.center) + (s : ℂ) * w := by ring
  rw [hrew, norm_add_sq_eq, hqn]
  have hd : dot (q - D.center) ((s : ℂ) * w) =
      s * D.radius * dot ((q - D.center) / (D.radius : ℂ)) w := by
    conv_lhs => rw [hq_eq]
    simp only [dot, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    ring
  have hsn : ‖(s : ℂ) * w‖ ^ 2 = s ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hd, hsn]
  have hd' : 2 * (s * D.radius * dot ((q - D.center) / (D.radius : ℂ)) w) =
      s * D.radius * ‖w‖ ^ 2 := by
    rw [show 2 * (s * D.radius * dot ((q - D.center) / (D.radius : ℂ)) w) =
      s * D.radius * (2 * dot ((q - D.center) / (D.radius : ℂ)) w) by ring, hdot]
  linarith

private lemma inward_bisector_mem_openDisks {D₁ D₂ : Disk}
    (h₂ : dist D₁.center D₂.center < D₁.radius + D₂.radius)
    {q : ℂ} (hq1 : q ∈ D₁.circle) (hq2 : q ∈ D₂.circle) :
    ∃ w : ℂ, ∀ ε : ℝ, 0 < ε → ε < min D₁.radius D₂.radius →
      q - (ε : ℂ) * w ∈ D₁.openDisk ∧ q - (ε : ℂ) * w ∈ D₂.openDisk := by
  set u₁ := (q - D₁.center) / (D₁.radius : ℂ)
  set u₂ := (q - D₂.center) / (D₂.radius : ℂ)
  have hu1 : ‖u₁‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg D₁.radius_pos.le]
    have : ‖q - D₁.center‖ = D₁.radius := by
      simpa [Disk.circle, Metric.mem_sphere, dist_eq_norm] using hq1
    rw [this, div_self D₁.radius_pos.ne']
  have hu2 : ‖u₂‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg D₂.radius_pos.le]
    have : ‖q - D₂.center‖ = D₂.radius := by
      simpa [Disk.circle, Metric.mem_sphere, dist_eq_norm] using hq2
    rw [this, div_self D₂.radius_pos.ne']
  refine ⟨u₁ + u₂, fun ε hε hε_lt => ?_⟩
  have hw_ne : u₁ + u₂ ≠ 0 := crossing_unit_sum_ne_zero h₂ hq1 hq2
  have hw_pos : 0 < ‖u₁ + u₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  have hd1 : 2 * dot u₁ (u₁ + u₂) = ‖u₁ + u₂‖ ^ 2 := unit_sum_norm_sq hu1 hu2
  have hd2 : 2 * dot u₂ (u₁ + u₂) = ‖u₁ + u₂‖ ^ 2 := by
    rw [add_comm u₁ u₂]; exact unit_sum_norm_sq hu2 hu1
  have hsub : q - (ε : ℂ) * (u₁ + u₂) = q + ((-ε : ℝ) : ℂ) * (u₁ + u₂) := by
    push_cast; ring
  have hε1 : ε < D₁.radius := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε2 : ε < D₂.radius := lt_of_lt_of_le hε_lt (min_le_right _ _)
  constructor
  · rw [Disk.openDisk, Metric.mem_ball, Complex.dist_eq, hsub]
    have hsq := crossing_shift_norm_sq hq1 hd1 (-ε)
    have hlt : ‖(q + ((-ε : ℝ) : ℂ) * (u₁ + u₂)) - D₁.center‖ ^ 2 < D₁.radius ^ 2 := by
      rw [hsq]
      linarith [mul_pos (mul_pos hε (sub_pos.mpr hε1)) hw_pos]
    nlinarith [norm_nonneg ((q + ((-ε : ℝ) : ℂ) * (u₁ + u₂)) - D₁.center), D₁.radius_pos]
  · rw [Disk.openDisk, Metric.mem_ball, Complex.dist_eq, hsub]
    have hsq := crossing_shift_norm_sq hq2 hd2 (-ε)
    have hlt : ‖(q + ((-ε : ℝ) : ℂ) * (u₁ + u₂)) - D₂.center‖ ^ 2 < D₂.radius ^ 2 := by
      rw [hsq]
      linarith [mul_pos (mul_pos hε (sub_pos.mpr hε2)) hw_pos]
    nlinarith [norm_nonneg ((q + ((-ε : ℝ) : ℂ) * (u₁ + u₂)) - D₂.center), D₂.radius_pos]

private lemma sub_norm_eq {D : Disk} {u : ℂ} (hu : u ∈ D.circle) :
    ‖u - D.center‖ = D.radius := by
  simpa [Disk.circle, Metric.mem_sphere, dist_eq_norm] using hu

private lemma sub_ne_zero_of_circle {D : Disk} {u : ℂ} (hu : u ∈ D.circle) :
    u - D.center ≠ 0 := by
  intro h
  have := sub_norm_eq hu
  rw [h, norm_zero] at this
  linarith [D.radius_pos]

private lemma angle_eq_of_exp_eq {θ₁ θ₂ : ℝ}
    (h10 : 0 ≤ θ₁) (h11 : θ₁ < 2 * Real.pi) (h20 : 0 ≤ θ₂) (h21 : θ₂ < 2 * Real.pi)
    (heq : Complex.exp (Complex.I * (θ₁ : ℂ)) = Complex.exp (Complex.I * (θ₂ : ℂ))) :
    θ₁ = θ₂ := by
  rw [exp_I_mul_eq, exp_I_mul_eq] at heq
  obtain ⟨hcos, hsin⟩ := Complex.mk.inj heq
  by_cases h1 : θ₁ ≤ Real.pi <;> by_cases h2 : θ₂ ≤ Real.pi
  · exact Real.injOn_cos ⟨h10, h1⟩ ⟨h20, h2⟩ hcos
  · push Not at h2
    have hs1 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi h10 h1
    have hs2 : Real.sin θ₂ < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := θ₂ - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith
    linarith
  · push Not at h1
    have hs2 : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_nonneg_of_le_pi h20 h2
    have hs1 : Real.sin θ₁ < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := θ₁ - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith
    linarith
  · push Not at h1 h2
    have hc : Real.cos (2 * Real.pi - θ₁) = Real.cos (2 * Real.pi - θ₂) := by
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos]
    have := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hc
    linarith

private lemma circle_exists_angle {D : Disk} {u z : ℂ}
    (hu : u ∈ D.circle) (hz : z ∈ D.circle) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * Real.pi ∧
      z = D.center + (u - D.center) * Complex.exp (Complex.I * (θ : ℂ)) := by
  by_cases hzu : z = u
  · exact ⟨0, le_rfl, by positivity, by simp [hzu]⟩
  · refine ⟨arcAngle (u - D.center) (z - D.center), (arcAngle_pos _ _).le, ?_,
      end_eq_of_mem_circle hu hz⟩
    linarith [arcAngle_add_symm hu hz (Ne.symm hzu), arcAngle_pos (z - D.center) (u - D.center)]

/-! ### Convexity, compactness, and Jordan curve frontier -/

/-- `overlap3 D` is convex. -/
theorem convex_overlap3 (D : Fin 3 → Disk) : Convex ℝ (overlap3 D) :=
  ((convex_closedBall (D 0).center (D 0).radius).inter
    (convex_closedBall (D 1).center (D 1).radius)).inter
    (convex_closedBall (D 2).center (D 2).radius)

/-- `overlap3 D` is compact. -/
theorem isCompact_overlap3 (D : Fin 3 → Disk) : IsCompact (overlap3 D) :=
  ((isCompact_closedBall (D 0).center (D 0).radius).inter
    (isCompact_closedBall (D 1).center (D 1).radius)).inter
    (isCompact_closedBall (D 2).center (D 2).radius)

/-- Whenever `overlap3 D` has nonempty interior, its frontier is a Jordan curve whose filled hull
is `overlap3 D` (TauCeti's convex Jordan-curve theorem). -/
theorem isJordanCurve_frontier_overlap3 (D : Fin 3 → Disk)
    (hne : (interior (overlap3 D)).Nonempty) :
    IsJordanCurve (frontier (overlap3 D)) ∧
      filledHull (frontier (overlap3 D)) = overlap3 D := by
  have hc := convex_overlap3 D
  have hk := isCompact_overlap3 D
  refine ⟨isJordanCurve_frontier_of_convex hc hne hk.isBounded, ?_⟩
  rw [hc.filledHull_frontier hne hk.isBounded, hk.isClosed.closure_eq]

/-! ### Covering and crossing exclusion lemmas -/

/-- **Jordan / filled-hull covering lemma** (Paper Sect. 2.1, L158–160):
if two closed discs `D_j, D_k` intersect (`(D_j ∩ D_k).Nonempty`) and a circle `C_i` is covered by
`D_j ∪ D_k`, then the entire closed disc `D_i` is contained in `D_j ∪ D_k`. -/
theorem disk_subset_union_of_circle_subset_union {Dᵢ Dⱼ Dₖ : Disk}
    (hjk : (overlap2 Dⱼ Dₖ).Nonempty)
    (hcov : Dᵢ.circle ⊆ Dⱼ.closed ∪ Dₖ.closed) :
    Dᵢ.closed ⊆ Dⱼ.closed ∪ Dₖ.closed := by
  obtain ⟨p, hpj, hpk⟩ := hjk
  intro x hx
  by_contra hx_out
  have hxp : x ≠ p := fun h => hx_out (Or.inl (h ▸ hpj))
  have hx_lt : dist x Dᵢ.center < Dᵢ.radius := by
    refine lt_of_le_of_ne (by simpa [Disk.closed, Metric.mem_closedBall] using hx) fun heq => ?_
    exact hx_out (hcov (Metric.mem_sphere.mpr heq))
  let γ : ℝ → ℂ := fun t => p + (t : ℂ) * (x - p)
  have hray_out : ∀ t : ℝ, 1 ≤ t → γ t ∉ Dⱼ.closed ∪ Dₖ.closed := by
    intro t ht hmem
    have ht_pos : 0 < t := by linarith
    have hinv_le : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
    have hconv_eq : (1 - t⁻¹) • p + t⁻¹ • γ t = x := by
      simp only [γ, Complex.real_smul]
      have htn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      push_cast
      field_simp [htn]
      ring
    rcases hmem with hj | hk
    · exact hx_out (Or.inl (hconv_eq ▸ (convex_closedBall Dⱼ.center Dⱼ.radius) hpj hj
        (by linarith) (by positivity) (by ring)))
    · exact hx_out (Or.inr (hconv_eq ▸ (convex_closedBall Dₖ.center Dₖ.radius) hpk hk
        (by linarith) (by positivity) (by ring)))
  have hxp_pos : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
  let T : ℝ := 1 + (Dᵢ.radius + dist p Dᵢ.center) / ‖x - p‖
  have hT_ge : 1 ≤ T :=
    le_add_of_nonneg_right (div_nonneg (add_nonneg Dᵢ.radius_pos.le dist_nonneg) hxp_pos.le)
  have hγ1 : γ 1 = x := by simp [γ]
  have hdist_T : Dᵢ.radius ≤ dist (γ T) Dᵢ.center := by
    have hdp : dist (γ T) p = T * ‖x - p‖ := by
      simp only [γ, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith : 0 ≤ T)]
    have hTmul : T * ‖x - p‖ = ‖x - p‖ + Dᵢ.radius + dist p Dᵢ.center := by
      simp only [T]; field_simp [hxp_pos.ne']; ring
    linarith [dist_triangle (γ T) Dᵢ.center p, dist_comm Dᵢ.center p]
  have hcont : ContinuousOn (fun t : ℝ => dist (γ t) Dᵢ.center) (Icc 1 T) := by
    have hγc : Continuous γ := by
      change Continuous (fun t : ℝ => p + (t : ℂ) * (x - p))
      fun_prop
    exact (hγc.dist continuous_const).continuousOn
  have hr_mem : Dᵢ.radius ∈ Icc (dist (γ 1) Dᵢ.center) (dist (γ T) Dᵢ.center) :=
    ⟨by rw [hγ1]; exact hx_lt.le, hdist_T⟩
  obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc hT_ge hcont hr_mem
  exact hray_out t₀ ht₀.1 (hcov (Metric.mem_sphere.mpr ht₀_eq))

/-- **No interior crossing under covering** (Paper Sect. 2.1, L160–162):
if `D_i ⊆ D_j ∪ D_k` and `C_j, C_k` cross transversally, then no crossing `q ∈ C_j ∩ C_k` lies in
`openDisk D_i`. -/
theorem crossing_notMem_openDisk_of_subset_union {Dᵢ Dⱼ Dₖ : Disk}
    (h₁ : |Dⱼ.radius - Dₖ.radius| < dist Dⱼ.center Dₖ.center)
    (h₂ : dist Dⱼ.center Dₖ.center < Dⱼ.radius + Dₖ.radius)
    (hsub : Dᵢ.closed ⊆ Dⱼ.closed ∪ Dₖ.closed)
    {q : ℂ} (hqj : q ∈ Dⱼ.circle) (hqk : q ∈ Dₖ.circle) :
    q ∉ Dᵢ.openDisk := by
  have _ := h₁
  intro hqi
  set uⱼ := (q - Dⱼ.center) / (Dⱼ.radius : ℂ)
  set uₖ := (q - Dₖ.center) / (Dₖ.radius : ℂ)
  set w := uⱼ + uₖ
  have hw_ne : w ≠ 0 := crossing_unit_sum_ne_zero h₂ hqj hqk
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have huj : ‖uⱼ‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Dⱼ.radius_pos.le,
      sub_norm_eq hqj, div_self Dⱼ.radius_pos.ne']
  have huk : ‖uₖ‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Dₖ.radius_pos.le,
      sub_norm_eq hqk, div_self Dₖ.radius_pos.ne']
  have hdⱼ : 2 * dot uⱼ w = ‖w‖ ^ 2 := unit_sum_norm_sq huj huk
  have hdₖ : 2 * dot uₖ w = ‖w‖ ^ 2 := by
    change 2 * dot uₖ (uⱼ + uₖ) = ‖uⱼ + uₖ‖ ^ 2
    rw [add_comm uⱼ uₖ]; exact unit_sum_norm_sq huk huj
  have hqi_lt : dist q Dᵢ.center < Dᵢ.radius := by
    simpa [Disk.openDisk, Metric.mem_ball] using hqi
  let ε : ℝ := (Dᵢ.radius - dist q Dᵢ.center) / (2 * ‖w‖)
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  let z : ℂ := q + (ε : ℂ) * w
  have hz_in : z ∈ Dᵢ.closed := by
    rw [Disk.closed, Metric.mem_closedBall]
    have hzq : dist z q = ε * ‖w‖ := by
      simp only [z, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hε_pos.le]
    have hεw : ε * ‖w‖ = (Dᵢ.radius - dist q Dᵢ.center) / 2 := by
      simp only [ε]; field_simp [hw_pos.ne']
    linarith [dist_triangle z q Dᵢ.center]
  have hsqⱼ := crossing_shift_norm_sq hqj hdⱼ ε
  have hsqₖ := crossing_shift_norm_sq hqk hdₖ ε
  have hw2_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_pos
  rcases hsub hz_in with hzj | hzk
  · have hle : ‖z - Dⱼ.center‖ ≤ Dⱼ.radius := by
      simpa [Disk.closed, Metric.mem_closedBall, Complex.dist_eq] using hzj
    have hsq_le : ‖q + (ε : ℂ) * w - Dⱼ.center‖ ^ 2 ≤ Dⱼ.radius ^ 2 := by
      change ‖z - Dⱼ.center‖ ^ 2 ≤ Dⱼ.radius ^ 2
      nlinarith [norm_nonneg (z - Dⱼ.center)]
    linarith [mul_pos (mul_pos hε_pos Dⱼ.radius_pos) hw2_pos,
      mul_pos (sq_pos_of_pos hε_pos) hw2_pos]
  · have hle : ‖z - Dₖ.center‖ ≤ Dₖ.radius := by
      simpa [Disk.closed, Metric.mem_closedBall, Complex.dist_eq] using hzk
    have hsq_le : ‖q + (ε : ℂ) * w - Dₖ.center‖ ^ 2 ≤ Dₖ.radius ^ 2 := by
      change ‖z - Dₖ.center‖ ^ 2 ≤ Dₖ.radius ^ 2
      nlinarith [norm_nonneg (z - Dₖ.center)]
    linarith [mul_pos (mul_pos hε_pos Dₖ.radius_pos) hw2_pos,
      mul_pos (sq_pos_of_pos hε_pos) hw2_pos]

/-! ### Circle–disc intersection as a CCW arc -/

/-- **Circle–disc intersection is a proper CCW arc**:
for crossing discs `D₁, D₂`, `C₁ ∩ D₂` is the closed CCW arc on `C₁` from `crossingRight D₁ D₂`
to `crossingLeft D₁ D₂`, and `C₁ ∩ openDisk D₂` is the corresponding open CCW arc. -/
theorem circle_inter_disk_eq_closedCCWArc {D₁ D₂ : Disk}
    (h₁ : |D₁.radius - D₂.radius| < dist D₁.center D₂.center)
    (h₂ : dist D₁.center D₂.center < D₁.radius + D₂.radius) :
    D₁.circle ∩ D₂.closed = closedCCWArc D₁ (crossingRight D₁ D₂) (crossingLeft D₁ D₂) ∧
      D₁.circle ∩ D₂.openDisk = openCCWArc D₁ (crossingRight D₁ D₂) (crossingLeft D₁ D₂) := by
  have hd : 0 < dist D₁.center D₂.center := lt_of_le_of_lt (abs_nonneg _) h₁
  have hhsq_pos : 0 < halfChordSq D₁.radius D₂.radius (dist D₁.center D₂.center) :=
    halfChordSq_pos h₁ h₂
  set d := dist D₁.center D₂.center
  set u := (D₂.center - D₁.center) / (d : ℂ)
  set a := radicalDist D₁.radius D₂.radius d
  set h := Real.sqrt (halfChordSq D₁.radius D₂.radius d)
  set pR := crossingRight D₁ D₂
  set pL := crossingLeft D₁ D₂
  have hr₁ : 0 < D₁.radius := D₁.radius_pos
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hhsq_pos
  have hh_sq : h ^ 2 = D₁.radius ^ 2 - a ^ 2 := by
    rw [Real.sq_sqrt hhsq_pos.le, halfChordSq_eq_sub_sq hd.ne']
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le]
    have : ‖D₂.center - D₁.center‖ = d := by
      rw [show ‖D₂.center - D₁.center‖ = dist D₂.center D₁.center from (Complex.dist_eq _ _).symm,
        dist_comm]
    rw [this, div_self hd.ne']
  have hdu : D₂.center - D₁.center = (d : ℂ) * u :=
    (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')).symm
  have hpR_vec : pR - D₁.center = ((a : ℂ) - (h : ℂ) * Complex.I) * u := by
    unfold pR crossingRight; dsimp only
    change D₁.center + (a : ℂ) * u - (h : ℂ) * (Complex.I * u) - D₁.center = _
    ring
  have hpL_vec : pL - D₁.center = ((a : ℂ) + (h : ℂ) * Complex.I) * u := by
    unfold pL crossingLeft; dsimp only
    change D₁.center + (a : ℂ) * u + (h : ℂ) * (Complex.I * u) - D₁.center = _
    ring
  have hpair := circle_inter_eq_pair h₁ h₂
  have hpR_c : pR ∈ D₁.circle := (hpair ▸ (by simp : pR ∈ ({pL, pR} : Set ℂ))).1
  have hpL_c : pL ∈ D₁.circle := (hpair ▸ (by simp : pL ∈ ({pL, pR} : Set ℂ))).1
  have hpR_c2 : pR ∈ D₂.circle := (hpair ▸ (by simp : pR ∈ ({pL, pR} : Set ℂ))).2
  set φ₀ : ℝ := Complex.arg ⟨a, h⟩
  have hφ₀_pos : 0 < φ₀ := by
    have : 0 < (⟨a, h⟩ : ℂ).im := hh_pos
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr this.le) fun heq => by
      have := Complex.arg_eq_zero_iff.mp heq.symm
      linarith [this.2]
  have hφ₀_lt_pi : φ₀ < Real.pi := by
    have hle := Complex.arg_le_pi ⟨a, h⟩
    refine lt_of_le_of_ne hle fun heq => ?_
    have := Complex.arg_eq_pi_iff.mp heq
    linarith [this.2]
  have hnorm_ah : ‖(⟨a, h⟩ : ℂ)‖ = D₁.radius := by
    have hsq : ‖(⟨a, h⟩ : ℂ)‖ ^ 2 = D₁.radius ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; linarith
    nlinarith [norm_nonneg (⟨a, h⟩ : ℂ)]
  have hpolar_pos : (a : ℂ) + (h : ℂ) * Complex.I =
      (D₁.radius : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) := by
    have h1 := (Complex.norm_mul_exp_arg_mul_I ⟨a, h⟩).symm
    rw [hnorm_ah, mul_comm (φ₀ : ℂ) Complex.I] at h1
    have heq : (⟨a, h⟩ : ℂ) = (a : ℂ) + (h : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [← heq]; exact h1
  have hpolar_neg : (a : ℂ) - (h : ℂ) * Complex.I =
      (D₁.radius : ℂ) * Complex.exp (Complex.I * ((-φ₀ : ℝ) : ℂ)) := by
    have hc := congrArg star hpolar_pos
    simp only [map_add, map_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_conj] at hc
    convert hc using 1
    · ring
    · congr 2; push_cast; ring
  have hcos_φ₀ : Real.cos φ₀ = a / D₁.radius := by
    have hre := congrArg Complex.re hpolar_pos
    rw [exp_I_mul_eq] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_self, add_zero] at hre
    field_simp [hr₁.ne']; linarith
  have hΔ : arcAngle (pR - D₁.center) (pL - D₁.center) = 2 * φ₀ := by
    have heq : pL - D₁.center = (pR - D₁.center) * Complex.exp (Complex.I * ((2 * φ₀ : ℝ) : ℂ)) :=
      by
      rw [hpL_vec, hpR_vec, hpolar_pos, hpolar_neg]
      have hexp : Complex.exp (Complex.I * ((-φ₀ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * φ₀ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (φ₀ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (D₁.radius : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) * u
          = (D₁.radius : ℂ) * (Complex.exp (Complex.I * ((-φ₀ : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((2 * φ₀ : ℝ) : ℂ))) * u := by rw [hexp]
        _ = (D₁.radius : ℂ) * Complex.exp (Complex.I * ((-φ₀ : ℝ) : ℂ)) * u *
              Complex.exp (Complex.I * ((2 * φ₀ : ℝ) : ℂ)) := by ring
    rw [heq]
    exact arcAngle_mul_exp (sub_ne_zero_of_circle hpR_c) (by linarith) (by linarith)
  have hdist_formula (θ : ℝ) :
      dist (D₁.center + (pR - D₁.center) * Complex.exp (Complex.I * (θ : ℂ))) D₂.center ^ 2 -
        D₂.radius ^ 2 = 2 * d * D₁.radius * (Real.cos φ₀ - Real.cos (θ - φ₀)) := by
    set z := D₁.center + (pR - D₁.center) * Complex.exp (Complex.I * (θ : ℂ))
    have hz_eq : z - D₂.center =
        ((D₁.radius : ℂ) * Complex.exp (Complex.I * ((θ - φ₀ : ℝ) : ℂ)) - (d : ℂ)) * u := by
      have hz1 : z - D₁.center = (pR - D₁.center) * Complex.exp (Complex.I * (θ : ℂ)) := by
        simp [z]
      have : z - D₂.center = (z - D₁.center) - (D₂.center - D₁.center) := by ring
      rw [this, hz1, hpR_vec, hpolar_neg, hdu]
      have hexp : Complex.exp (Complex.I * ((-φ₀ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (θ : ℂ)) =
          Complex.exp (Complex.I * ((θ - φ₀ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (D₁.radius : ℂ) * Complex.exp (Complex.I * ((-φ₀ : ℝ) : ℂ)) * u *
              Complex.exp (Complex.I * (θ : ℂ)) - (d : ℂ) * u
          = ((D₁.radius : ℂ) * (Complex.exp (Complex.I * ((-φ₀ : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (θ : ℂ))) - (d : ℂ)) * u := by ring
        _ = ((D₁.radius : ℂ) * Complex.exp (Complex.I * ((θ - φ₀ : ℝ) : ℂ)) - (d : ℂ)) * u := by
              rw [hexp]
    have hnorm : dist z D₂.center ^ 2 =
        D₁.radius ^ 2 + d ^ 2 - 2 * d * D₁.radius * Real.cos (θ - φ₀) := by
      rw [Complex.dist_eq, hz_eq, norm_mul, hu_norm, mul_one,
        Complex.sq_norm, Complex.normSq_apply, exp_I_mul_eq]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.sub_im, Complex.mul_im, add_zero]
      nlinarith [Real.sin_sq_add_cos_sq (θ - φ₀)]
    have hr2_eq : D₂.radius ^ 2 = D₁.radius ^ 2 + d ^ 2 - 2 * d * a := by
      have ha_sub : (a - d) ^ 2 + h ^ 2 = D₂.radius ^ 2 := by
        rw [hh_sq]
        change (radicalDist D₁.radius D₂.radius d - d) ^ 2 +
          (D₁.radius ^ 2 - (radicalDist D₁.radius D₂.radius d) ^ 2) = D₂.radius ^ 2
        unfold radicalDist; field_simp; ring
      nlinarith
    have hda : a = D₁.radius * Real.cos φ₀ := by rw [hcos_φ₀]; field_simp [hr₁.ne']
    rw [hnorm, hr2_eq, hda]; ring
  have hcos_le_iff {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 2 * Real.pi) :
      Real.cos φ₀ ≤ Real.cos (θ - φ₀) ↔ θ ≤ 2 * φ₀ := by
    constructor
    · intro hle
      by_contra hgt; push Not at hgt
      by_cases hpi : θ - φ₀ ≤ Real.pi
      · have := Real.strictAntiOn_cos (a := φ₀) (b := θ - φ₀)
          ⟨hφ₀_pos.le, hφ₀_lt_pi.le⟩ ⟨by linarith, hpi⟩ (by linarith)
        linarith
      · push Not at hpi
        have hsym : Real.cos (θ - φ₀) = Real.cos (2 * Real.pi - (θ - φ₀)) := by
          rw [Real.cos_two_pi_sub]
        have := Real.strictAntiOn_cos (a := φ₀) (b := 2 * Real.pi - (θ - φ₀))
          ⟨hφ₀_pos.le, hφ₀_lt_pi.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
        linarith
    · intro hle
      by_cases hge : φ₀ ≤ θ
      · exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith, by linarith⟩ ⟨hφ₀_pos.le, hφ₀_lt_pi.le⟩ (by linarith)
      · push Not at hge
        rw [← Real.cos_neg (θ - φ₀)]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith, by linarith⟩ ⟨hφ₀_pos.le, hφ₀_lt_pi.le⟩ (by linarith)
  have hcos_lt_iff {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 2 * Real.pi) :
      Real.cos φ₀ < Real.cos (θ - φ₀) ↔ 0 < θ ∧ θ < 2 * φ₀ := by
    constructor
    · intro hlt
      have hle : θ ≤ 2 * φ₀ := (hcos_le_iff hθ0 hθ1).mp hlt.le
      refine ⟨lt_of_le_of_ne hθ0 fun heq => ?_, lt_of_le_of_ne hle fun heq => ?_⟩
      · subst heq; simp [Real.cos_neg] at hlt
      · subst heq; ring_nf at hlt; linarith
    · rintro ⟨hgt0, hlt2⟩
      by_cases hge : φ₀ ≤ θ
      · exact Real.strictAntiOn_cos
          ⟨by linarith, by linarith⟩ ⟨hφ₀_pos.le, hφ₀_lt_pi.le⟩ (by linarith)
      · push Not at hge
        rw [← Real.cos_neg (θ - φ₀)]
        exact Real.strictAntiOn_cos
          ⟨by linarith, by linarith⟩ ⟨hφ₀_pos.le, hφ₀_lt_pi.le⟩ (by linarith)
  have hmem_c1 (θ : ℝ) :
      D₁.center + (pR - D₁.center) * Complex.exp (Complex.I * (θ : ℂ)) ∈ D₁.circle := by
    rw [Disk.circle, Metric.mem_sphere, Complex.dist_eq, add_sub_cancel_left,
      norm_mul, sub_norm_eq hpR_c, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2d : 0 < 2 * d * D₁.radius := by positivity
  constructor
  · ext z
    simp only [mem_inter_iff, closedCCWArc, mem_ofPred_eq, hΔ]
    constructor
    · rintro ⟨hz1, hz2⟩
      obtain ⟨θ, hθ0, hθ1, hz_eq⟩ := circle_exists_angle hpR_c hz1
      refine ⟨θ, hθ0, (hcos_le_iff hθ0 hθ1).mp ?_, hz_eq⟩
      have hle : dist z D₂.center ≤ D₂.radius := by
        simpa [Disk.closed, Metric.mem_closedBall] using hz2
      have hsq : dist z D₂.center ^ 2 - D₂.radius ^ 2 ≤ 0 := by
        nlinarith [dist_nonneg (x := z) (y := D₂.center)]
      rw [hz_eq, hdist_formula] at hsq
      nlinarith
    · rintro ⟨θ, hθ0, hθ1, hz_eq⟩
      refine ⟨hz_eq ▸ hmem_c1 θ, ?_⟩
      rw [Disk.closed, Metric.mem_closedBall]
      have hcos : Real.cos φ₀ ≤ Real.cos (θ - φ₀) :=
        (hcos_le_iff hθ0 (by linarith)).mpr hθ1
      have hsq : dist z D₂.center ^ 2 - D₂.radius ^ 2 ≤ 0 := by
        rw [hz_eq, hdist_formula]; nlinarith
      nlinarith [dist_nonneg (x := z) (y := D₂.center), D₂.radius_pos]
  · ext z
    simp only [mem_inter_iff, openCCWArc, mem_ofPred_eq, hΔ]
    constructor
    · rintro ⟨hz1, hz2⟩
      obtain ⟨θ, hθ0, hθ1, hz_eq⟩ := circle_exists_angle hpR_c hz1
      obtain ⟨hp, hlt⟩ := (hcos_lt_iff hθ0 hθ1).mp (by
        have hlt : dist z D₂.center < D₂.radius := by
          simpa [Disk.openDisk, Metric.mem_ball] using hz2
        have hsq : dist z D₂.center ^ 2 - D₂.radius ^ 2 < 0 := by
          nlinarith [dist_nonneg (x := z) (y := D₂.center)]
        rw [hz_eq, hdist_formula] at hsq
        nlinarith)
      exact ⟨θ, hp, hlt, hz_eq⟩
    · rintro ⟨θ, hθ0, hθ1, hz_eq⟩
      refine ⟨hz_eq ▸ hmem_c1 θ, ?_⟩
      rw [Disk.openDisk, Metric.mem_ball]
      have hcos : Real.cos φ₀ < Real.cos (θ - φ₀) :=
        (hcos_lt_iff hθ0.le (by linarith)).mpr ⟨hθ0, hθ1⟩
      have hsq : dist z D₂.center ^ 2 - D₂.radius ^ 2 < 0 := by
        rw [hz_eq, hdist_formula]; nlinarith
      nlinarith [dist_nonneg (x := z) (y := D₂.center), D₂.radius_pos]

/-! ### Six-case analysis of two proper CCW arcs on a circle -/

private lemma mem_arc_iff_angle {D : Disk} {a₁ u v : ℂ}
    (ha₁ : a₁ ∈ D.circle) (hu : u ∈ D.circle) (_hv : v ∈ D.circle)
    (huv : u ≠ v)
    {θ β₁ β₂ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 2 * Real.pi)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 2 * Real.pi)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 2 * Real.pi)
    (hu_eq : u = D.center + (a₁ - D.center) * Complex.exp (Complex.I * (β₁ : ℂ)))
    (hv_eq : v = D.center + (a₁ - D.center) * Complex.exp (Complex.I * (β₂ : ℂ))) :
    let z := D.center + (a₁ - D.center) * Complex.exp (Complex.I * (θ : ℂ))
    (z ∈ openCCWArc D u v ↔
      if β₁ < β₂ then β₁ < θ ∧ θ < β₂ else β₁ < θ ∨ θ < β₂) ∧
    (z ∈ closedCCWArc D u v ↔
      if β₁ < β₂ then β₁ ≤ θ ∧ θ ≤ β₂ else β₁ ≤ θ ∨ θ ≤ β₂) := by
  dsimp only
  set z := D.center + (a₁ - D.center) * Complex.exp (Complex.I * (θ : ℂ))
  have ha_ne : a₁ - D.center ≠ 0 := sub_ne_zero_of_circle ha₁
  have hu_ne : u - D.center ≠ 0 := sub_ne_zero_of_circle hu
  have hβ_ne : β₁ ≠ β₂ := by
    intro h; apply huv; rw [hu_eq, hv_eq, h]
  have hrel (φ : ℝ) :
      D.center + (a₁ - D.center) * Complex.exp (Complex.I * (φ : ℂ)) =
        D.center + (u - D.center) * Complex.exp (Complex.I * ((φ - β₁ : ℝ) : ℂ)) := by
    have hu' : u - D.center = (a₁ - D.center) * Complex.exp (Complex.I * (β₁ : ℂ)) := by
      rw [hu_eq]; ring
    rw [hu', mul_assoc, ← Complex.exp_add]
    congr 3; push_cast; ring
  have hrel_add (φ : ℝ) :
      D.center + (a₁ - D.center) * Complex.exp (Complex.I * (φ : ℂ)) =
        D.center + (u - D.center) *
          Complex.exp (Complex.I * ((φ - β₁ + 2 * Real.pi : ℝ) : ℂ)) := by
    have hu' : u - D.center = (a₁ - D.center) * Complex.exp (Complex.I * (β₁ : ℂ)) := by
      rw [hu_eq]; ring
    rw [hu', mul_assoc, ← Complex.exp_add]
    congr 2
    have hexp : Complex.I * (β₁ : ℂ) + Complex.I * ((φ - β₁ + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (φ : ℂ) + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hΔ : arcAngle (u - D.center) (v - D.center) =
      if β₁ < β₂ then β₂ - β₁ else β₂ - β₁ + 2 * Real.pi := by
    split_ifs with hlt
    · have : v - D.center = (u - D.center) * Complex.exp (Complex.I * ((β₂ - β₁ : ℝ) : ℂ)) := by
        have := hrel β₂; rw [← hv_eq] at this; linear_combination this
      rw [this]
      exact arcAngle_mul_exp hu_ne (by linarith) (by linarith)
    · push Not at hlt
      have hgt : β₂ < β₁ := lt_of_le_of_ne hlt hβ_ne.symm
      have : v - D.center =
          (u - D.center) * Complex.exp (Complex.I * ((β₂ - β₁ + 2 * Real.pi : ℝ) : ℂ)) := by
        have := hrel_add β₂; rw [← hv_eq] at this; linear_combination this
      rw [this]
      exact arcAngle_mul_exp hu_ne (by linarith) (by linarith)
  have huniq {α₁ α₂ : ℝ} (h10 : 0 ≤ α₁) (h11 : α₁ < 2 * Real.pi)
      (h20 : 0 ≤ α₂) (h21 : α₂ < 2 * Real.pi)
      (heq : D.center + (u - D.center) * Complex.exp (Complex.I * (α₁ : ℂ)) =
        D.center + (u - D.center) * Complex.exp (Complex.I * (α₂ : ℂ))) : α₁ = α₂ := by
    have hmul : (u - D.center) * Complex.exp (Complex.I * (α₁ : ℂ)) =
        (u - D.center) * Complex.exp (Complex.I * (α₂ : ℂ)) := by linear_combination heq
    exact angle_eq_of_exp_eq h10 h11 h20 h21 (mul_left_cancel₀ hu_ne hmul)
  have hΔ_lt : arcAngle (u - D.center) (v - D.center) < 2 * Real.pi := by
    rw [hΔ]
    split_ifs with hlt
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp hlt) hβ_ne.symm]
  have hparam : ∃ α : ℝ, 0 ≤ α ∧ α < 2 * Real.pi ∧
      z = D.center + (u - D.center) * Complex.exp (Complex.I * (α : ℂ)) ∧
      α = if β₁ ≤ θ then θ - β₁ else θ - β₁ + 2 * Real.pi := by
    split_ifs with hle
    · exact ⟨θ - β₁, by linarith, by linarith, hrel θ, rfl⟩
    · exact ⟨θ - β₁ + 2 * Real.pi, by linarith, by linarith, hrel_add θ, rfl⟩
  obtain ⟨α, hα0, hα1, hz_α, hα_eq⟩ := hparam
  constructor
  · rw [openCCWArc, mem_ofPred_eq]
    have hiff : (∃ φ, 0 < φ ∧ φ < arcAngle (u - D.center) (v - D.center) ∧
        z = D.center + (u - D.center) * Complex.exp (Complex.I * (φ : ℂ))) ↔
        0 < α ∧ α < arcAngle (u - D.center) (v - D.center) := by
      constructor
      · rintro ⟨φ, hφ0, hφ1, hze⟩
        have := huniq hα0 hα1 hφ0.le (lt_trans hφ1 hΔ_lt) (hz_α.symm.trans hze)
        subst this; exact ⟨hφ0, hφ1⟩
      · rintro ⟨ha0, ha1⟩; exact ⟨α, ha0, ha1, hz_α⟩
    rw [hiff, hΔ, hα_eq]
    by_cases h1 : β₁ < β₂ <;> by_cases h2 : β₁ ≤ θ <;> simp only [h1, h2, ↓reduceIte]
    · exact ⟨fun ⟨ha, hb⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨ha, hb⟩ => ⟨by linarith, by linarith⟩⟩
    · exact ⟨fun ⟨_, hb⟩ => by linarith, fun ⟨ha, _⟩ => by linarith⟩
    · exact ⟨fun ⟨ha, _⟩ => Or.inl (by linarith),
        fun h => ⟨by rcases h with h | h <;> linarith,
                  by rcases h with h | h <;> linarith⟩⟩
    · exact ⟨fun ⟨_, hb⟩ => Or.inr (by linarith),
        fun h => ⟨by rcases h with h | h <;> linarith,
                  by rcases h with h | h <;> linarith⟩⟩
  · rw [closedCCWArc, mem_ofPred_eq]
    have hiff : (∃ φ, 0 ≤ φ ∧ φ ≤ arcAngle (u - D.center) (v - D.center) ∧
        z = D.center + (u - D.center) * Complex.exp (Complex.I * (φ : ℂ))) ↔
        α ≤ arcAngle (u - D.center) (v - D.center) := by
      constructor
      · rintro ⟨φ, hφ0, hφ1, hze⟩
        have := huniq hα0 hα1 hφ0 (lt_of_le_of_lt hφ1 hΔ_lt) (hz_α.symm.trans hze)
        subst this; exact hφ1
      · intro ha1; exact ⟨α, hα0, ha1, hz_α⟩
    rw [hiff, hΔ, hα_eq]
    by_cases h1 : β₁ < β₂ <;> by_cases h2 : β₁ ≤ θ <;>
      simp only [h1, h2, ↓reduceIte, true_and, false_and, true_or, false_or]
    · exact ⟨fun hb => by linarith, fun hb => by linarith⟩
    · exact ⟨fun hb => by linarith, False.elim⟩
    · exact ⟨fun _ => trivial, fun _ => by linarith⟩
    · exact ⟨fun hb => by linarith, fun h => by linarith⟩

private lemma two_arcs_analysis {D : Disk} {a₁ a₂ b₁ b₂ : ℂ}
    (ha₁ : a₁ ∈ D.circle) (ha₂ : a₂ ∈ D.circle) (hb₁ : b₁ ∈ D.circle) (hb₂ : b₂ ∈ D.circle)
    (ha12 : a₁ ≠ a₂) (hb12 : b₁ ≠ b₂)
    (ha1b1 : a₁ ≠ b₁) (ha1b2 : a₁ ≠ b₂) (ha2b1 : a₂ ≠ b₁) (ha2b2 : a₂ ≠ b₂) :
    let Sa : Set ℂ := ({a₁, a₂} : Set ℂ) ∩ openCCWArc D b₁ b₂
    let Sb : Set ℂ := ({b₁, b₂} : Set ℂ) ∩ openCCWArc D a₁ a₂
    let A := closedCCWArc D a₁ a₂
    let B := closedCCWArc D b₁ b₂
    ((Sa ∪ Sb).ncard = 0 ∨ (Sa ∪ Sb).ncard = 2 ∨ (Sa ∪ Sb).ncard = 4) ∧
    ((Sa ∪ Sb).ncard = 4 ↔ D.circle ⊆ A ∪ B) ∧
    ((A ∩ B).Nonempty → 2 ≤ (Sa ∪ Sb).ncard) ∧
    (a₁ ∈ openCCWArc D b₁ b₂ → a₂ ∈ openCCWArc D b₁ b₂ →
      b₁ ∉ openCCWArc D a₁ a₂ → b₂ ∉ openCCWArc D a₁ a₂ →
      A ⊆ openCCWArc D b₁ b₂) := by
  dsimp only
  set Sa : Set ℂ := ({a₁, a₂} : Set ℂ) ∩ openCCWArc D b₁ b₂
  set Sb : Set ℂ := ({b₁, b₂} : Set ℂ) ∩ openCCWArc D a₁ a₂
  set A := closedCCWArc D a₁ a₂
  set B := closedCCWArc D b₁ b₂
  set Bo := openCCWArc D b₁ b₂
  set Ao := openCCWArc D a₁ a₂
  let p : ℝ → ℂ := fun θ => D.center + (a₁ - D.center) * Complex.exp (Complex.I * (θ : ℂ))
  have hp_mem (θ : ℝ) : p θ ∈ D.circle := by
    rw [Disk.circle, Metric.mem_sphere, Complex.dist_eq]
    simp only [p, add_sub_cancel_left, norm_mul, sub_norm_eq ha₁,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  set α : ℝ := arcAngle (a₁ - D.center) (a₂ - D.center)
  set β₁ : ℝ := arcAngle (a₁ - D.center) (b₁ - D.center)
  set β₂ : ℝ := arcAngle (a₁ - D.center) (b₂ - D.center)
  have hα0 : 0 < α := arcAngle_pos _ _
  have hα1 : α < 2 * Real.pi := by
    linarith [arcAngle_add_symm ha₁ ha₂ ha12, arcAngle_pos (a₂ - D.center) (a₁ - D.center)]
  have hβ₁0 : 0 < β₁ := arcAngle_pos _ _
  have hβ₁1 : β₁ < 2 * Real.pi := by
    linarith [arcAngle_add_symm ha₁ hb₁ ha1b1, arcAngle_pos (b₁ - D.center) (a₁ - D.center)]
  have hβ₂0 : 0 < β₂ := arcAngle_pos _ _
  have hβ₂1 : β₂ < 2 * Real.pi := by
    linarith [arcAngle_add_symm ha₁ hb₂ ha1b2, arcAngle_pos (b₂ - D.center) (a₁ - D.center)]
  have ha1_eq : a₁ = p 0 := by simp [p]
  have ha2_eq : a₂ = p α := end_eq_of_mem_circle ha₁ ha₂
  have hb1_eq : b₁ = p β₁ := end_eq_of_mem_circle ha₁ hb₁
  have hb2_eq : b₂ = p β₂ := end_eq_of_mem_circle ha₁ hb₂
  have hαβ₁ : α ≠ β₁ := fun h => ha2b1 (by rw [ha2_eq, hb1_eq, h])
  have hαβ₂ : α ≠ β₂ := fun h => ha2b2 (by rw [ha2_eq, hb2_eq, h])
  have hβ₁β₂ : β₁ ≠ β₂ := fun h => hb12 (by rw [hb1_eq, hb2_eq, h])
  have hA_iff (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 2 * Real.pi) :
      (p θ ∈ Ao ↔ 0 < θ ∧ θ < α) ∧ (p θ ∈ A ↔ θ ≤ α) := by
    have := mem_arc_iff_angle ha₁ ha₁ ha₂ ha12 h0 h1 le_rfl (by positivity)
      hα0.le hα1 ha1_eq ha2_eq
    simpa [hα0, h0] using this
  have hB_iff (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 2 * Real.pi) :
      (p θ ∈ Bo ↔ if β₁ < β₂ then β₁ < θ ∧ θ < β₂ else β₁ < θ ∨ θ < β₂) ∧
      (p θ ∈ B ↔ if β₁ < β₂ then β₁ ≤ θ ∧ θ ≤ β₂ else β₁ ≤ θ ∨ θ ≤ β₂) :=
    mem_arc_iff_angle ha₁ hb₁ hb₂ hb12 h0 h1 hβ₁0.le hβ₁1 hβ₂0.le hβ₂1 hb1_eq hb2_eq
  have ha1_B : a₁ ∈ Bo ↔ β₂ < β₁ := by
    rw [ha1_eq, (hB_iff 0 le_rfl (by positivity)).1]
    by_cases h : β₁ < β₂ <;> simp only [h, ↓reduceIte]
    · exact ⟨fun ⟨hx, _⟩ => by linarith, fun hx => by linarith⟩
    · exact ⟨fun _ => lt_of_le_of_ne (not_lt.mp h) hβ₁β₂.symm, fun _ => Or.inr hβ₂0⟩
  have ha2_B : a₂ ∈ Bo ↔ if β₁ < β₂ then β₁ < α ∧ α < β₂ else β₁ < α ∨ α < β₂ := by
    rw [ha2_eq, (hB_iff α hα0.le hα1).1]
  have hb1_A : b₁ ∈ Ao ↔ β₁ < α := by
    rw [hb1_eq, (hA_iff β₁ hβ₁0.le hβ₁1).1]; simp [hβ₁0]
  have hb2_A : b₂ ∈ Ao ↔ β₂ < α := by
    rw [hb2_eq, (hA_iff β₂ hβ₂0.le hβ₂1).1]; simp [hβ₂0]
  classical
  have hncard : (Sa ∪ Sb).ncard =
      (if a₁ ∈ Bo then 1 else 0) + (if a₂ ∈ Bo then 1 else 0) +
      (if b₁ ∈ Ao then 1 else 0) + (if b₂ ∈ Ao then 1 else 0) := by
    have hfin : ∀ s : Set ℂ, s ⊆ {a₁, a₂, b₁, b₂} → s.Finite := fun s hs =>
      (Set.toFinite ({a₁, a₂, b₁, b₂} : Set ℂ)).subset hs
    have hSa_eq : Sa = (if a₁ ∈ Bo then {a₁} else ∅) ∪ (if a₂ ∈ Bo then {a₂} else ∅) := by
      ext z; simp only [Sa, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_union]
      by_cases h1 : a₁ ∈ Bo <;> by_cases h2 : a₂ ∈ Bo <;> simp only [h1, h2, ↓reduceIte,
        mem_singleton_iff, mem_empty_iff_false, or_false, false_or]
      · exact ⟨fun ⟨hz, _⟩ => hz, fun hz => ⟨hz, hz.elim (· ▸ h1) (· ▸ h2)⟩⟩
      · exact ⟨fun ⟨hz, hzb⟩ => hz.elim id fun h => (h2 (h ▸ hzb)).elim,
          fun hz => ⟨Or.inl hz, hz ▸ h1⟩⟩
      · exact ⟨fun ⟨hz, hzb⟩ => hz.elim (fun h => (h1 (h ▸ hzb)).elim) id,
          fun hz => ⟨Or.inr hz, hz ▸ h2⟩⟩
      · exact ⟨fun ⟨hz, hzb⟩ => hz.elim (fun h => h1 (h ▸ hzb)) (fun h => h2 (h ▸ hzb)),
          False.elim⟩
    have hSb_eq : Sb = (if b₁ ∈ Ao then {b₁} else ∅) ∪ (if b₂ ∈ Ao then {b₂} else ∅) := by
      ext z; simp only [Sb, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_union]
      by_cases h1 : b₁ ∈ Ao <;> by_cases h2 : b₂ ∈ Ao <;> simp only [h1, h2, ↓reduceIte,
        mem_singleton_iff, mem_empty_iff_false, or_false, false_or]
      · exact ⟨fun ⟨hz, _⟩ => hz, fun hz => ⟨hz, hz.elim (· ▸ h1) (· ▸ h2)⟩⟩
      · exact ⟨fun ⟨hz, hza⟩ => hz.elim id fun h => (h2 (h ▸ hza)).elim,
          fun hz => ⟨Or.inl hz, hz ▸ h1⟩⟩
      · exact ⟨fun ⟨hz, hza⟩ => hz.elim (fun h => (h1 (h ▸ hza)).elim) id,
          fun hz => ⟨Or.inr hz, hz ▸ h2⟩⟩
      · exact ⟨fun ⟨hz, hza⟩ => hz.elim (fun h => h1 (h ▸ hza)) (fun h => h2 (h ▸ hza)),
          False.elim⟩
    have hcard_if (x : ℂ) (P : Prop) [Decidable P] :
        (if P then ({x} : Set ℂ) else ∅).ncard = if P then 1 else 0 := by
      split_ifs <;> simp
    have h12 : Disjoint (if a₁ ∈ Bo then ({a₁} : Set ℂ) else ∅)
        (if a₂ ∈ Bo then ({a₂} : Set ℂ) else ∅) := by
      split_ifs <;> simp [ha12]
    have h34 : Disjoint (if b₁ ∈ Ao then ({b₁} : Set ℂ) else ∅)
        (if b₂ ∈ Ao then ({b₂} : Set ℂ) else ∅) := by
      split_ifs <;> simp [hb12]
    have hSaSb : Disjoint Sa Sb := by
      rw [Set.disjoint_left]
      rintro z ⟨hza, _⟩ ⟨hzb, _⟩
      rcases hza with rfl | rfl <;> rcases hzb with rfl | rfl <;> contradiction
    rw [Set.ncard_union_eq hSaSb (hfin _ (by intro z hz; rcases hz.1 with rfl | rfl <;> simp))
        (hfin _ (by intro z hz; rcases hz.1 with rfl | rfl <;> simp)),
      hSa_eq, hSb_eq,
      Set.ncard_union_eq h12 (by split_ifs <;> simp) (by split_ifs <;> simp),
      Set.ncard_union_eq h34 (by split_ifs <;> simp) (by split_ifs <;> simp),
      hcard_if, hcard_if, hcard_if, hcard_if]
    omega
  -- Helper to extract contradiction from circle ⊆ A ∪ B at an uncovered angle
  have not_cov_of_gap (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 2 * Real.pi)
      (hA : ¬ θ ≤ α) (hB : ¬ if β₁ < β₂ then β₁ ≤ θ ∧ θ ≤ β₂ else β₁ ≤ θ ∨ θ ≤ β₂) :
      ¬ D.circle ⊆ A ∪ B := by
    intro hcov
    rcases hcov (hp_mem θ) with ha | hb
    · exact hA ((hA_iff θ h0 h1).2.mp ha)
    · exact hB ((hB_iff θ h0 h1).2.mp hb)
  have hif {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
      (if P then (1 : ℕ) else 0) = if Q then 1 else 0 := by
    by_cases hP : P
    · rw [ite_eq_left hP, ite_eq_left (h.mp hP)]
    · rw [ite_eq_right hP, ite_eq_right (mt h.mpr hP)]
  have hncard' : (Sa ∪ Sb).ncard =
      (if β₂ < β₁ then 1 else 0) +
      (if (if β₁ < β₂ then β₁ < α ∧ α < β₂ else β₁ < α ∨ α < β₂) then 1 else 0) +
      (if β₁ < α then 1 else 0) + (if β₂ < α then 1 else 0) := by
    rw [hncard, hif ha1_B, hif ha2_B, hif hb1_A, hif hb2_A]
  -- Helper: all 6 linear orderings of α, β₁, β₂
  have h1 := lt_or_gt_of_ne hαβ₁
  have h2 := lt_or_gt_of_ne hαβ₂
  have h3 := lt_or_gt_of_ne hβ₁β₂
  have eval_case :
      (α < β₁ ∧ β₁ < β₂ → (Sa ∪ Sb).ncard = 0) ∧
      (α < β₂ ∧ β₂ < β₁ → (Sa ∪ Sb).ncard = 2) ∧
      (β₂ < α ∧ α < β₁ → (Sa ∪ Sb).ncard = 2) ∧
      (β₁ < α ∧ α < β₂ → (Sa ∪ Sb).ncard = 2) ∧
      (β₁ < β₂ ∧ β₂ < α → (Sa ∪ Sb).ncard = 2) ∧
      (β₂ < β₁ ∧ β₁ < α → (Sa ∪ Sb).ncard = 4) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨ha, hb⟩ <;> rw [hncard']
    · have c1 : ¬ β₂ < β₁ := by linarith
      have c2 : β₁ < β₂ := by linarith
      have c4 : ¬ β₁ < α := by linarith
      have c5 : ¬ β₂ < α := by linarith
      have c6 : α < β₂ := by linarith
      simp only [c1, c2, c4, c5, c6, false_and, ↓reduceIte]
    · have c1 : β₂ < β₁ := by linarith
      have c2 : ¬ β₁ < β₂ := by linarith
      have c4 : ¬ β₁ < α := by linarith
      have c5 : ¬ β₂ < α := by linarith
      have c6 : α < β₂ := by linarith
      simp only [c1, c2, c4, c5, c6, or_true, ↓reduceIte]
    · have c1 : β₂ < β₁ := by linarith
      have c2 : ¬ β₁ < β₂ := by linarith
      have c4 : ¬ β₁ < α := by linarith
      have c5 : β₂ < α := by linarith
      have c6 : ¬ α < β₂ := by linarith
      simp only [c1, c2, c4, c5, c6, or_false, ↓reduceIte]
    · have c1 : ¬ β₂ < β₁ := by linarith
      have c2 : β₁ < β₂ := by linarith
      have c4 : β₁ < α := by linarith
      have c5 : ¬ β₂ < α := by linarith
      have c6 : α < β₂ := by linarith
      simp only [c1, c2, c4, c5, c6, true_and, ↓reduceIte]
    · have c1 : ¬ β₂ < β₁ := by linarith
      have c2 : β₁ < β₂ := by linarith
      have c4 : β₁ < α := by linarith
      have c5 : β₂ < α := by linarith
      have c6 : ¬ α < β₂ := by linarith
      simp only [c1, c2, c4, c5, c6, and_false, ↓reduceIte]
    · have c1 : β₂ < β₁ := by linarith
      have c2 : ¬ β₁ < β₂ := by linarith
      have c4 : β₁ < α := by linarith
      have c5 : β₂ < α := by linarith
      have c6 : ¬ α < β₂ := by linarith
      simp only [c1, c2, c4, c5, c6, or_false, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: ncard ∈ {0, 2, 4}
    rcases h1 with hα1' | h1α <;> rcases h2 with hα2' | h2α <;> rcases h3 with h12' | h21'
    · exact Or.inl (eval_case.1 ⟨hα1', h12'⟩)
    · exact Or.inr (Or.inl (eval_case.2.1 ⟨hα2', h21'⟩))
    · linarith
    · exact Or.inr (Or.inl (eval_case.2.2.1 ⟨h2α, hα1'⟩))
    · exact Or.inr (Or.inl (eval_case.2.2.2.1 ⟨h1α, hα2'⟩))
    · linarith
    · exact Or.inr (Or.inl (eval_case.2.2.2.2.1 ⟨h12', h2α⟩))
    · exact Or.inr (Or.inr (eval_case.2.2.2.2.2 ⟨h21', h1α⟩))
  · -- Part 2: ncard = 4 ↔ circle ⊆ A ∪ B
    rcases h1 with hα1' | h1α <;> rcases h2 with hα2' | h2α <;> rcases h3 with h12' | h21'
    · rw [eval_case.1 ⟨hα1', h12'⟩]
      exact ⟨by omega, fun hc => (not_cov_of_gap ((α + β₁) / 2) (by linarith) (by linarith)
        (by linarith) (by rw [ite_eq_left h12']; rintro ⟨hx, _⟩; linarith) hc).elim⟩
    · rw [eval_case.2.1 ⟨hα2', h21'⟩]
      exact ⟨by omega, fun hc => (not_cov_of_gap ((β₂ + β₁) / 2) (by linarith) (by linarith)
        (by linarith) (by rw [ite_eq_right (not_lt.mpr h21'.le)]
                          rintro (hx | hx) <;> linarith) hc).elim⟩
    · linarith
    · rw [eval_case.2.2.1 ⟨h2α, hα1'⟩]
      exact ⟨by omega, fun hc => (not_cov_of_gap ((α + β₁) / 2) (by linarith) (by linarith)
        (by linarith) (by rw [ite_eq_right (not_lt.mpr h21'.le)]
                          rintro (hx | hx) <;> linarith) hc).elim⟩
    · rw [eval_case.2.2.2.1 ⟨h1α, hα2'⟩]
      exact ⟨by omega, fun hc => (not_cov_of_gap ((β₂ + 2 * Real.pi) / 2) (by linarith)
        (by linarith) (by linarith) (by rw [ite_eq_left h12']; rintro ⟨_, hx⟩; linarith) hc).elim⟩
    · linarith
    · rw [eval_case.2.2.2.2.1 ⟨h12', h2α⟩]
      exact ⟨by omega, fun hc => (not_cov_of_gap ((α + 2 * Real.pi) / 2) (by linarith)
        (by linarith) (by linarith) (by rw [ite_eq_left h12']; rintro ⟨_, hx⟩; linarith) hc).elim⟩
    · rw [eval_case.2.2.2.2.2 ⟨h21', h1α⟩]
      refine ⟨fun _ z hz => ?_, fun _ => rfl⟩
      obtain ⟨θ, hθ0, hθ1, hz_eq⟩ := circle_exists_angle ha₁ hz
      rw [hz_eq]
      by_cases hθa : θ ≤ α
      · exact Or.inl ((hA_iff θ hθ0 hθ1).2.mpr hθa)
      · exact Or.inr ((hB_iff θ hθ0 hθ1).2.mpr
          (by rw [ite_eq_right (not_lt.mpr h21'.le)]; exact Or.inl (by linarith)))
  · -- Part 3: (A ∩ B).Nonempty → 2 ≤ ncard
    rintro ⟨q, hqA, hqB⟩
    have hq_c : q ∈ D.circle := by
      rcases hqA with ⟨θ, _, _, rfl⟩; exact hp_mem θ
    obtain ⟨θ, hθ0, hθ1, hq_eq⟩ := circle_exists_angle ha₁ hq_c
    rw [hq_eq] at hqA hqB
    have hleA : θ ≤ α := (hA_iff θ hθ0 hθ1).2.mp hqA
    have hleB := (hB_iff θ hθ0 hθ1).2.mp hqB
    rcases h1 with hα1' | h1α <;> rcases h2 with hα2' | h2α <;> rcases h3 with h12' | h21'
    · rw [ite_eq_left h12'] at hleB; linarith
    · rw [eval_case.2.1 ⟨hα2', h21'⟩]
    · linarith
    · rw [eval_case.2.2.1 ⟨h2α, hα1'⟩]
    · rw [eval_case.2.2.2.1 ⟨h1α, hα2'⟩]
    · linarith
    · rw [eval_case.2.2.2.2.1 ⟨h12', h2α⟩]
    · rw [eval_case.2.2.2.2.2 ⟨h21', h1α⟩]; omega
  · -- Part 4: a₁, a₂ ∈ Bo and b₁, b₂ ∉ Ao → A ⊆ Bo
    intro h1B h2B h1nA h2nA z hzA
    rw [ha1_B] at h1B
    rw [ha2_B, ite_eq_right (not_lt.mpr h1B.le)] at h2B
    rw [hb1_A] at h1nA
    rw [hb2_A] at h2nA
    have hα_lt_β₂ : α < β₂ := by rcases h2B with h | h <;> linarith
    obtain ⟨θ, hθ0, hθ1, hz_eq⟩ := hzA
    rw [hz_eq, (hB_iff θ hθ0 (lt_of_le_of_lt hθ1 hα1)).1,
      ite_eq_right (not_lt.mpr h1B.le)]
    exact Or.inr (by linarith)

/-! ### Vertex counts and arc counts -/

/-- Number of boundary arc components carried by circle `C_i` in a reduced configuration:
defined as half the number of vertices on `C_i` (proved below to equal the exact number of
connected components of `C_i ∩ overlap3 D`). -/
def arcCount (D : Fin 3 → Disk) (i : Fin 3) : ℕ :=
  ((D i).circle ∩ vertexSet D).ncard / 2

private lemma pairVertices_symm (D : Fin 3 → Disk) (i j k : Fin 3) :
    pairVertices D i j k = pairVertices D j i k := by
  ext z; simp only [pairVertices, mem_inter_iff]; tauto

private lemma pairVertices_finite {D : Fin 3 → Disk} (hR : ReducedConfig D)
    {i j k : Fin 3} (hij : i ≠ j) : (pairVertices D i j k).Finite := by
  have ⟨h1, h2⟩ := hR.1 i j hij
  have hsub : pairVertices D i j k ⊆ (D i).circle ∩ (D j).circle := inter_subset_left
  rw [circle_inter_eq_pair h1 h2] at hsub
  exact (Set.toFinite _).subset hsub

private lemma pairVertices_ncard_le_two {D : Fin 3 → Disk} (hR : ReducedConfig D)
    {i j k : Fin 3} (hij : i ≠ j) : (pairVertices D i j k).ncard ≤ 2 := by
  have ⟨h1, h2⟩ := hR.1 i j hij
  have hsub : pairVertices D i j k ⊆ (D i).circle ∩ (D j).circle := inter_subset_left
  calc (pairVertices D i j k).ncard
      ≤ ((D i).circle ∩ (D j).circle).ncard :=
        Set.ncard_le_ncard hsub (by rw [circle_inter_eq_pair h1 h2]; exact Set.toFinite _)
    _ = 2 := ncard_circle_inter_eq_two h1 h2

private lemma pairVertices_disjoint {D : Fin 3 → Disk} (hR : ReducedConfig D)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Disjoint (pairVertices D i j k) (pairVertices D i k j) := by
  rw [Set.disjoint_left]
  rintro p ⟨⟨hi, hj⟩, _⟩ ⟨⟨_, hk⟩, _⟩
  exact hR.2 i j k hij hjk hik p hi hj hk

/-- For a reduced configuration, `vertexSet D` is finite (at most 6 points) and the three
pair-vertex sets are pairwise disjoint. -/
theorem vertexSet_finite_and_disjoint {D : Fin 3 → Disk} (hR : ReducedConfig D) :
    (vertexSet D).Finite ∧
      Disjoint (pairVertices D 0 1 2) (pairVertices D 0 2 1) ∧
      Disjoint (pairVertices D 0 1 2) (pairVertices D 1 2 0) ∧
      Disjoint (pairVertices D 0 2 1) (pairVertices D 1 2 0) := by
  refine ⟨((pairVertices_finite hR (by decide)).union (pairVertices_finite hR (by decide))).union
      (pairVertices_finite hR (by decide)), ?_, ?_, ?_⟩
  · exact pairVertices_disjoint hR (by decide) (by decide) (by decide)
  · rw [pairVertices_symm D 0 1 2]
    exact pairVertices_disjoint hR (by decide) (by decide) (by decide)
  · rw [pairVertices_symm D 0 2 1, pairVertices_symm D 1 2 0]
    exact pairVertices_disjoint hR (by decide) (by decide) (by decide)

private lemma circle_inter_vertexSet_eq {D : Fin 3 → Disk} {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (D i).circle ∩ vertexSet D = pairVertices D i j k ∪ pairVertices D i k j := by
  ext z
  fin_cases i <;> fin_cases j <;> fin_cases k
    <;> first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik |
    (simp only [vertexSet, pairVertices, mem_inter_iff, mem_union,
      Disk.circle, Disk.openDisk, mem_sphere, mem_ball]
     constructor
     · rintro ⟨hi, (⟨⟨ha, hb⟩, hc⟩ | ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩⟩
       all_goals
         first
         | exact Or.inl ⟨⟨ha, hb⟩, hc⟩
         | exact Or.inl ⟨⟨hb, ha⟩, hc⟩
         | exact Or.inr ⟨⟨ha, hb⟩, hc⟩
         | exact Or.inr ⟨⟨hb, ha⟩, hc⟩
         | exact (lt_irrefl _ (by simpa only [Fin.zero_eta, Fin.mk_one] using hi ▸ hc)).elim
     · rintro (⟨⟨ha, hb⟩, hc⟩ | ⟨⟨ha, hb⟩, hc⟩)
       all_goals
         first
         | exact ⟨ha, Or.inl (Or.inl ⟨⟨ha, hb⟩, hc⟩)⟩
         | exact ⟨ha, Or.inl (Or.inr ⟨⟨ha, hb⟩, hc⟩)⟩
         | exact ⟨ha, Or.inr ⟨⟨ha, hb⟩, hc⟩⟩
         | exact ⟨ha, Or.inl (Or.inl ⟨⟨hb, ha⟩, hc⟩)⟩
         | exact ⟨ha, Or.inl (Or.inr ⟨⟨hb, ha⟩, hc⟩)⟩
         | exact ⟨ha, Or.inr ⟨⟨hb, ha⟩, hc⟩⟩)

private lemma reduced_two_arcs_spec {D : Fin 3 → Disk} (hR : ReducedConfig D)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let a₁ := crossingRight (D i) (D j)
    let a₂ := crossingLeft (D i) (D j)
    let b₁ := crossingRight (D i) (D k)
    let b₂ := crossingLeft (D i) (D k)
    let A := closedCCWArc (D i) a₁ a₂
    let B := closedCCWArc (D i) b₁ b₂
    ((D i).circle ∩ vertexSet D =
      (({a₁, a₂} : Set ℂ) ∩ openCCWArc (D i) b₁ b₂) ∪
      (({b₁, b₂} : Set ℂ) ∩ openCCWArc (D i) a₁ a₂)) ∧
    (((D i).circle ∩ vertexSet D).ncard = 0 ∨
      ((D i).circle ∩ vertexSet D).ncard = 2 ∨
      ((D i).circle ∩ vertexSet D).ncard = 4) ∧
    (((D i).circle ∩ vertexSet D).ncard = 4 ↔ (D i).circle ⊆ (D j).closed ∪ (D k).closed) ∧
    ((A ∩ B).Nonempty → 2 ≤ ((D i).circle ∩ vertexSet D).ncard) ∧
    (a₁ ∈ (D k).openDisk → a₂ ∈ (D k).openDisk →
      b₁ ∉ (D j).openDisk → b₂ ∉ (D j).openDisk →
      (D i).circle ∩ (D j).closed ⊆ (D k).openDisk) := by
  have ⟨hij1, hij2⟩ := hR.1 i j hij
  have ⟨hik1, hik2⟩ := hR.1 i k hik
  set a₁ := crossingRight (D i) (D j)
  set a₂ := crossingLeft (D i) (D j)
  set b₁ := crossingRight (D i) (D k)
  set b₂ := crossingLeft (D i) (D k)
  have hpair_ij := circle_inter_eq_pair hij1 hij2
  have hpair_ik := circle_inter_eq_pair hik1 hik2
  have ha1_m : a₁ ∈ (D i).circle ∩ (D j).circle := hpair_ij ▸ (by simp [a₁])
  have ha2_m : a₂ ∈ (D i).circle ∩ (D j).circle := hpair_ij ▸ (by simp [a₂])
  have hb1_m : b₁ ∈ (D i).circle ∩ (D k).circle := hpair_ik ▸ (by simp [b₁])
  have hb2_m : b₂ ∈ (D i).circle ∩ (D k).circle := hpair_ik ▸ (by simp [b₂])
  have ha12 : a₁ ≠ a₂ := (crossingLeft_ne_crossingRight hij1 hij2).symm
  have hb12 : b₁ ≠ b₂ := (crossingLeft_ne_crossingRight hik1 hik2).symm
  have hne_ab {a b : ℂ} (ha : a ∈ (D i).circle ∩ (D j).circle)
      (hb : b ∈ (D i).circle ∩ (D k).circle) : a ≠ b :=
    fun h => hR.2 i j k hij hjk hik a ha.1 ha.2 (h ▸ hb.2)
  have ⟨hAj_c, hAj_o⟩ := circle_inter_disk_eq_closedCCWArc hij1 hij2
  have ⟨hAk_c, hAk_o⟩ := circle_inter_disk_eq_closedCCWArc hik1 hik2
  have hpv1 : pairVertices D i j k = ({a₁, a₂} : Set ℂ) ∩ openCCWArc (D i) b₁ b₂ := by
    rw [pairVertices, hpair_ij, Set.pair_comm]
    ext z; simp only [mem_inter_iff]
    rw [← hAk_o]
    constructor
    · rintro ⟨hzp, hzk⟩
      refine ⟨hzp, ?_, hzk⟩
      rcases hzp with rfl | rfl <;> [exact ha1_m.1; exact ha2_m.1]
    · rintro ⟨hzp, _, hzk⟩; exact ⟨hzp, hzk⟩
  have hpv2 : pairVertices D i k j = ({b₁, b₂} : Set ℂ) ∩ openCCWArc (D i) a₁ a₂ := by
    rw [pairVertices, hpair_ik, Set.pair_comm]
    ext z; simp only [mem_inter_iff]
    rw [← hAj_o]
    constructor
    · rintro ⟨hzp, hzj⟩
      refine ⟨hzp, ?_, hzj⟩
      rcases hzp with rfl | rfl <;> [exact hb1_m.1; exact hb2_m.1]
    · rintro ⟨hzp, _, hzj⟩; exact ⟨hzp, hzj⟩
  have heq_v : (D i).circle ∩ vertexSet D =
      (({a₁, a₂} : Set ℂ) ∩ openCCWArc (D i) b₁ b₂) ∪
      (({b₁, b₂} : Set ℂ) ∩ openCCWArc (D i) a₁ a₂) := by
    rw [circle_inter_vertexSet_eq hij hjk hik, hpv1, hpv2]
  have ⟨h1, h2, h3, h4⟩ := two_arcs_analysis ha1_m.1 ha2_m.1 hb1_m.1 hb2_m.1
    ha12 hb12 (hne_ab ha1_m hb1_m) (hne_ab ha1_m hb2_m) (hne_ab ha2_m hb1_m) (hne_ab ha2_m hb2_m)
  refine ⟨heq_v, heq_v ▸ h1, ?_, heq_v ▸ h3, ?_⟩
  · rw [heq_v, h2, ← hAj_c, ← hAk_c]
    constructor
    · intro hsub z hz
      rcases hsub hz with ⟨_, hzj⟩ | ⟨_, hzk⟩ <;> [exact Or.inl hzj; exact Or.inr hzk]
    · intro hsub z hz
      rcases hsub hz with hzj | hzk <;> [exact Or.inl ⟨hz, hzj⟩; exact Or.inr ⟨hz, hzk⟩]
  · intro h1k h2k h1nj h2nj z hz
    rw [hAj_c] at hz
    have hsub := h4
      (by rw [← hAk_o]; exact ⟨ha1_m.1, h1k⟩)
      (by rw [← hAk_o]; exact ⟨ha2_m.1, h2k⟩)
      (fun h => h1nj (by rw [← hAj_o] at h; exact h.2))
      (fun h => h2nj (by rw [← hAj_o] at h; exact h.2))
    exact (hAk_o ▸ hsub hz).2

/-- **Arc-endpoint parity & covering criterion on circle `C_i`** (Paper Sect. 2.1, L155–158):
for any reduced configuration and distinct indices `i, j, k`:
1. The number of vertices on `C_i` is even:
   `2 * arcCount D i = (pairVertices D i j k).ncard + (pairVertices D i k j).ncard`.
2. `arcCount D i ≤ 2`.
3. `arcCount D i = 2 ↔ (D i).circle ⊆ (D j).closed ∪ (D k).closed`. -/
theorem arcCount_spec {D : Fin 3 → Disk} (hR : ReducedConfig D) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    2 * arcCount D i = (pairVertices D i j k).ncard + (pairVertices D i k j).ncard ∧
      arcCount D i ≤ 2 ∧
      (arcCount D i = 2 ↔ (D i).circle ⊆ (D j).closed ∪ (D k).closed) := by
  have ⟨_, hcases, hcov_iff, _, _⟩ := reduced_two_arcs_spec hR hij hjk hik
  have hsum : ((D i).circle ∩ vertexSet D).ncard =
      (pairVertices D i j k).ncard + (pairVertices D i k j).ncard := by
    rw [circle_inter_vertexSet_eq hij hjk hik,
      Set.ncard_union_eq (pairVertices_disjoint hR hij hjk hik)
        (pairVertices_finite hR hij) (pairVertices_finite hR hik)]
  refine ⟨?_, ?_, ?_⟩
  · unfold arcCount; rcases hcases with h | h | h <;> omega
  · unfold arcCount; rcases hcases with h | h | h <;> omega
  · rw [← hcov_iff]; unfold arcCount; rcases hcases with h | h | h <;> omega

private lemma vertexCount_eq_sum_pairs {D : Fin 3 → Disk} (hR : ReducedConfig D) :
    vertexCount D = (pairVertices D 0 1 2).ncard + (pairVertices D 0 2 1).ncard +
      (pairVertices D 1 2 0).ncard := by
  have ⟨_, hd01_02, hd01_12, hd02_12⟩ := vertexSet_finite_and_disjoint hR
  have hf01 := pairVertices_finite hR (i := 0) (j := 1) (k := 2) (by decide)
  have hf02 := pairVertices_finite hR (i := 0) (j := 2) (k := 1) (by decide)
  have hf12 := pairVertices_finite hR (i := 1) (j := 2) (k := 0) (by decide)
  unfold vertexCount vertexSet
  rw [Set.ncard_union_eq (hd01_12.union_left hd02_12) (hf01.union hf02) hf12,
    Set.ncard_union_eq hd01_02 hf01 hf02]

/-- **Total vertex count equals sum of arc counts**: `V = a₀ + a₁ + a₂` (Paper Sect. 2.1, L155). -/
theorem vertexCount_eq_sum_arcCount {D : Fin 3 → Disk} (hR : ReducedConfig D) :
    vertexCount D = arcCount D 0 + arcCount D 1 + arcCount D 2 := by
  have h0 := (arcCount_spec hR (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)).1
  have h1 := (arcCount_spec hR (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)).1
  have h2 := (arcCount_spec hR (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)).1
  rw [pairVertices_symm D 1 0 2] at h1
  rw [pairVertices_symm D 2 0 1, pairVertices_symm D 2 1 0] at h2
  have hv := vertexCount_eq_sum_pairs hR
  omega

/-! ### Empty overlap criterion -/

/-- **Empty overlap criterion** (Paper Sect. 2.1, L168–170):
for a reduced non-degenerate configuration, `R = ∅ ↔ interior R = ∅ ↔ V = 0`. -/
theorem overlap3_eq_empty_iff_vertexCount_eq_zero {D : Fin 3 → Disk} (hR : ReducedConfig D) :
    overlap3 D = ∅ ↔ interior (overlap3 D) = ∅ ∧ vertexCount D = 0 := by
  have ⟨hvf, _, _, _⟩ := vertexSet_finite_and_disjoint hR
  constructor
  · intro hempty
    refine ⟨by rw [hempty, interior_empty], ?_⟩
    rw [vertexCount, Set.ncard_eq_zero hvf]
    ext p
    simp only [mem_empty_iff_false, iff_false]
    intro hp
    have hmem : p ∈ overlap3 D := by
      rcases hp with (⟨⟨h0, h1⟩, h2⟩ | ⟨⟨h0, h2⟩, h1⟩) | ⟨⟨h1, h2⟩, h0⟩
      · exact ⟨⟨sphere_subset_closedBall h0, sphere_subset_closedBall h1⟩,
          ball_subset_closedBall h2⟩
      · exact ⟨⟨sphere_subset_closedBall h0, ball_subset_closedBall h1⟩,
          sphere_subset_closedBall h2⟩
      · exact ⟨⟨ball_subset_closedBall h0, sphere_subset_closedBall h1⟩,
          sphere_subset_closedBall h2⟩
    rw [hempty] at hmem; exact hmem
  · rintro ⟨hint, hV⟩
    -- First show interior (overlap3 D) = ∅ → overlap3 D = ∅
    have _ := hV
    by_contra hne
    have hne' : (overlap3 D).Nonempty := Set.ne_empty_iff_nonempty.mp hne
    obtain ⟨p, ⟨hp0, hp1⟩, hp2⟩ := hne'
    have hp_int : (interior (overlap3 D)).Nonempty := by
      have hsub_open : (D 0).openDisk ∩ (D 1).openDisk ∩ (D 2).openDisk ⊆ interior (overlap3 D) :=
        interior_maximal (fun z hz =>
          ⟨⟨ball_subset_closedBall hz.1.1, ball_subset_closedBall hz.1.2⟩,
            ball_subset_closedBall hz.2⟩)
          (((isOpen_ball.inter isOpen_ball).inter isOpen_ball))
      have step1 {a b c : Fin 3} (ha : p ∈ (D a).circle) (hb : p ∈ (D b).openDisk)
          (hc : p ∈ (D c).openDisk)
          (hmem : ∀ z, z ∈ (D a).openDisk ∩ (D b).openDisk ∩ (D c).openDisk →
            z ∈ (D 0).openDisk ∩ (D 1).openDisk ∩ (D 2).openDisk) :
          (interior (overlap3 D)).Nonempty := by
        have hopen : IsOpen ((D b).openDisk ∩ (D c).openDisk) := isOpen_ball.inter isOpen_ball
        have hcont : Continuous (fun ε : ℝ => p - (ε : ℂ) * (p - (D a).center)) := by fun_prop
        have h0 : p - ((0 : ℝ) : ℂ) * (p - (D a).center) ∈ (D b).openDisk ∩ (D c).openDisk := by
          simpa using ⟨hb, hc⟩
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (hopen.preimage hcont) 0 h0
        let ε := min (δ / 2) (1 / 2)
        have hε_pos : 0 < ε := by positivity
        have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hε_lt_1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        have hbc := hδ (show ε ∈ Metric.ball 0 δ by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt_δ)
        have hda : p - (ε : ℂ) * (p - (D a).center) ∈ (D a).openDisk := by
          rw [Disk.openDisk, Metric.mem_ball, Complex.dist_eq]
          have : p - (ε : ℂ) * (p - (D a).center) - (D a).center =
              ((1 - ε : ℝ) : ℂ) * (p - (D a).center) := by push_cast; ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            sub_norm_eq ha]
          nlinarith [(D a).radius_pos]
        exact ⟨_, hsub_open (hmem _ ⟨⟨hda, hbc.1⟩, hbc.2⟩)⟩
      have step2 {a b c : Fin 3} (hab : a ≠ b) (ha : p ∈ (D a).circle) (hb : p ∈ (D b).circle)
          (hc : p ∈ (D c).openDisk)
          (hmem : ∀ z, z ∈ (D a).openDisk ∩ (D b).openDisk ∩ (D c).openDisk →
            z ∈ (D 0).openDisk ∩ (D 1).openDisk ∩ (D 2).openDisk) :
          (interior (overlap3 D)).Nonempty := by
        obtain ⟨w, hw⟩ := inward_bisector_mem_openDisks (hR.1 a b hab).2 ha hb
        have hcont : Continuous (fun ε : ℝ => p - (ε : ℂ) * w) := by fun_prop
        have h0 : p - ((0 : ℝ) : ℂ) * w ∈ (D c).openDisk := by simpa using hc
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (isOpen_ball.preimage hcont) 0 h0
        let ε := min (δ / 2) (min (D a).radius (D b).radius / 2)
        have hε_pos : 0 < ε := lt_min (by positivity)
          (div_pos (lt_min (D a).radius_pos (D b).radius_pos) (by norm_num))
        have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hε_lt_r : ε < min (D a).radius (D b).radius :=
          lt_of_le_of_lt (min_le_right _ _)
            (half_lt_self (lt_min (D a).radius_pos (D b).radius_pos))
        have hcz := hδ (show ε ∈ Metric.ball 0 δ by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt_δ)
        have ⟨haz, hbz⟩ := hw ε hε_pos hε_lt_r
        exact ⟨_, hsub_open (hmem _ ⟨⟨haz, hbz⟩, hcz⟩)⟩
      rcases (by simpa [Disk.closed, Metric.mem_closedBall] using hp0 :
        dist p (D 0).center ≤ (D 0).radius).eq_or_lt with h0 | h0 <;>
      rcases (by simpa [Disk.closed, Metric.mem_closedBall] using hp1 :
        dist p (D 1).center ≤ (D 1).radius).eq_or_lt with h1 | h1 <;>
      rcases (by simpa [Disk.closed, Metric.mem_closedBall] using hp2 :
        dist p (D 2).center ≤ (D 2).radius).eq_or_lt with h2' | h2'
      · exact (hR.2 0 1 2 (by decide) (by decide) (by decide) p h0 h1 h2').elim
      · exact step2 (by decide) h0 h1 h2' (fun _ h => h)
      · exact step2 (by decide) h0 h2' h1 (fun _ ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩)
      · exact step1 h0 h1 h2' (fun _ h => h)
      · exact step2 (by decide) h1 h2' h0 (fun _ ⟨⟨b, c⟩, a⟩ => ⟨⟨a, b⟩, c⟩)
      · exact step1 h1 h0 h2' (fun _ ⟨⟨b, a⟩, c⟩ => ⟨⟨a, b⟩, c⟩)
      · exact step1 h2' h0 h1 (fun _ ⟨⟨c, a⟩, b⟩ => ⟨⟨a, b⟩, c⟩)
      · exact ⟨p, hsub_open ⟨⟨h0, h1⟩, h2'⟩⟩
    rw [hint] at hp_int
    exact hp_int.ne_empty rfl

/-- Equivalent simpler form: for a reduced configuration, `V = 0 ↔ overlap3 D = ∅`. -/
theorem vertexCount_eq_zero_iff {D : Fin 3 → Disk} (hR : ReducedConfig D) :
    vertexCount D = 0 ↔ overlap3 D = ∅ := by
  constructor
  · intro hV
    rw [overlap3_eq_empty_iff_vertexCount_eq_zero hR]
    refine ⟨?_, hV⟩
    by_contra hne
    have hJ := (isJordanCurve_frontier_overlap3 D (Set.ne_empty_iff_nonempty.mp hne)).1
    obtain ⟨q, hq_fr⟩ := hJ.nonempty
    have hq_mem : q ∈ overlap3 D := (isCompact_overlap3 D).isClosed.frontier_subset hq_fr
    have hq_nint : q ∉ interior (overlap3 D) := hq_fr.2
    have hsub_open : (D 0).openDisk ∩ (D 1).openDisk ∩ (D 2).openDisk ⊆ interior (overlap3 D) :=
      interior_maximal (fun z hz =>
        ⟨⟨ball_subset_closedBall hz.1.1, ball_subset_closedBall hz.1.2⟩,
          ball_subset_closedBall hz.2⟩)
        ((isOpen_ball.inter isOpen_ball).inter isOpen_ball)
    have hpair_ge {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
        (hqi : q ∈ (D i).circle) (hqj : q ∈ (D j).closed) (hqk : q ∈ (D k).closed) :
        2 ≤ vertexCount D := by
      have ⟨_, _, _, hne_ge, _⟩ := reduced_two_arcs_spec hR hij hjk hik
      have ⟨hAj_c, _⟩ := circle_inter_disk_eq_closedCCWArc (hR.1 i j hij).1 (hR.1 i j hij).2
      have ⟨hAk_c, _⟩ := circle_inter_disk_eq_closedCCWArc (hR.1 i k hik).1 (hR.1 i k hik).2
      have hge := hne_ge ⟨q, hAj_c ▸ ⟨hqi, hqj⟩, hAk_c ▸ ⟨hqi, hqk⟩⟩
      have ⟨hvf, _, _, _⟩ := vertexSet_finite_and_disjoint hR
      exact le_trans hge (Set.ncard_le_ncard inter_subset_right hvf)
    have hge : 2 ≤ vertexCount D := by
      obtain ⟨⟨h0, h1⟩, h2⟩ := hq_mem
      rcases (by simpa [Disk.closed, Metric.mem_closedBall] using h0 :
        dist q (D 0).center ≤ (D 0).radius).eq_or_lt with h0' | h0'
      · exact hpair_ge (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) h0' h1 h2
      rcases (by simpa [Disk.closed, Metric.mem_closedBall] using h1 :
        dist q (D 1).center ≤ (D 1).radius).eq_or_lt with h1' | h1'
      · exact hpair_ge (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) h1' h0 h2
      rcases (by simpa [Disk.closed, Metric.mem_closedBall] using h2 :
        dist q (D 2).center ≤ (D 2).radius).eq_or_lt with h2' | h2'
      · exact hpair_ge (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) h2' h0 h1
      exact (hq_nint (hsub_open ⟨⟨h0', h1'⟩, h2'⟩)).elim
    omega
  · intro hempty
    exact ((overlap3_eq_empty_iff_vertexCount_eq_zero hR).mp hempty).2

/-! ### Main Proposition: `V ∈ {0, 2, 3, 4}` and exact topologies -/

private lemma arcCount_eq_two_imp_opposite_zero {D : Fin 3 → Disk} (hR : ReducedConfig D)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ha : arcCount D i = 2) : (pairVertices D j k i).ncard = 0 := by
  have hcov := (arcCount_spec hR hij hjk hik).2.2.mp ha
  have ⟨h1, h2⟩ := hR.1 j k hjk
  have hjk_ne : (overlap2 (D j) (D k)).Nonempty := by
    have hp := circle_inter_eq_pair h1 h2 ▸ (by simp : crossingLeft (D j) (D k) ∈
      ({crossingLeft (D j) (D k), crossingRight (D j) (D k)} : Set ℂ))
    exact ⟨_, sphere_subset_closedBall hp.1, sphere_subset_closedBall hp.2⟩
  have hsub := disk_subset_union_of_circle_subset_union hjk_ne hcov
  have hempty : pairVertices D j k i = ∅ := by
    ext q; simp only [pairVertices, mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨hqj, hqk⟩, hqi⟩
    exact crossing_notMem_openDisk_of_subset_union h1 h2 hsub hqj hqk hqi
  simp [hempty]

private lemma reduced_constraints {D : Fin 3 → Disk} (hR : ReducedConfig D) :
    vertexCount D = (pairVertices D 0 1 2).ncard + (pairVertices D 0 2 1).ncard +
      (pairVertices D 1 2 0).ncard ∧
    (pairVertices D 0 1 2).ncard ≤ 2 ∧
    (pairVertices D 0 2 1).ncard ≤ 2 ∧
    (pairVertices D 1 2 0).ncard ≤ 2 ∧
    2 * arcCount D 0 = (pairVertices D 0 1 2).ncard + (pairVertices D 0 2 1).ncard ∧
    2 * arcCount D 1 = (pairVertices D 0 1 2).ncard + (pairVertices D 1 2 0).ncard ∧
    2 * arcCount D 2 = (pairVertices D 0 2 1).ncard + (pairVertices D 1 2 0).ncard ∧
    (arcCount D 0 = 2 → (pairVertices D 1 2 0).ncard = 0) ∧
    (arcCount D 1 = 2 → (pairVertices D 0 2 1).ncard = 0) ∧
    (arcCount D 2 = 2 → (pairVertices D 0 1 2).ncard = 0) := by
  have h0 := (arcCount_spec hR (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)).1
  have h1 := (arcCount_spec hR (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)).1
  have h2 := (arcCount_spec hR (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)).1
  rw [pairVertices_symm D 1 0 2] at h1
  rw [pairVertices_symm D 2 0 1, pairVertices_symm D 2 1 0] at h2
  refine ⟨vertexCount_eq_sum_pairs hR,
    pairVertices_ncard_le_two hR (by decide),
    pairVertices_ncard_le_two hR (by decide),
    pairVertices_ncard_le_two hR (by decide),
    h0, h1, h2,
    arcCount_eq_two_imp_opposite_zero hR (by decide) (by decide) (by decide),
    fun ha => by
      have := arcCount_eq_two_imp_opposite_zero hR (i := 1) (j := 0) (k := 2)
        (by decide) (by decide) (by decide) ha
      simpa using this,
    fun ha => by
      have := arcCount_eq_two_imp_opposite_zero hR (i := 2) (j := 0) (k := 1)
        (by decide) (by decide) (by decide) ha
      simpa using this⟩

/-- **Paper Proposition, Part 1 (Vertex Count)** (Sect. 2.1, L145–150):
for any reduced configuration without a crossing on the third circle,
`V ∈ {0, 2, 3, 4}` (in particular `V ≠ 1` and `V ≤ 4`). -/
theorem proposition_vertexCount {D : Fin 3 → Disk} (hR : ReducedConfig D) :
    vertexCount D = 0 ∨ vertexCount D = 2 ∨ vertexCount D = 3 ∨ vertexCount D = 4 := by
  have ⟨hV, hv01, hv02, hv12, ha0, ha1, ha2, h0z, h1z, h2z⟩ := reduced_constraints hR
  omega

private lemma lens_of_pairVertices_two {D : Fin 3 → Disk} (hR : ReducedConfig D)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hvij : (pairVertices D i j k).ncard = 2)
    (hvik : (pairVertices D i k j).ncard = 0)
    (hvjk : (pairVertices D j k i).ncard = 0) :
    vertexSet D = pairVertices D i j k ∧
      overlap3 D = overlap2 (D i) (D j) := by
  have hfik := pairVertices_finite hR (k := j) hik
  have hfjk := pairVertices_finite hR (k := i) hjk
  have heik : pairVertices D i k j = ∅ := (Set.ncard_eq_zero hfik).mp hvik
  have hejk : pairVertices D j k i = ∅ := (Set.ncard_eq_zero hfjk).mp hvjk
  have hvs : vertexSet D = pairVertices D i j k := by
    have h01 : pairVertices D 1 0 2 = pairVertices D 0 1 2 := pairVertices_symm _ _ _ _
    have h02 : pairVertices D 2 0 1 = pairVertices D 0 2 1 := pairVertices_symm _ _ _ _
    have h12 : pairVertices D 2 1 0 = pairVertices D 1 2 0 := pairVertices_symm _ _ _ _
    fin_cases i <;> fin_cases j <;> fin_cases k
      <;> first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik |
      (simp only [vertexSet, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          h01, h02, h12] at heik hejk ⊢
       rw [heik, hejk]
       simp only [union_empty, empty_union])
  have hsub_pair (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (hvab : (pairVertices D a b c).ncard = 2) (hvac : pairVertices D a c b = ∅) :
      (D a).circle ∩ (D b).closed ⊆ (D c).openDisk := by
    have ⟨h1, h2⟩ := hR.1 a b hab
    have hpair := circle_inter_eq_pair h1 h2
    have heq_pv : pairVertices D a b c = (D a).circle ∩ (D b).circle :=
      Set.eq_of_subset_of_ncard_le inter_subset_left
        (by rw [hvab, ncard_circle_inter_eq_two h1 h2])
        (by rw [hpair]; exact Set.toFinite _)
    have hR_in : crossingRight (D a) (D b) ∈ (D c).openDisk :=
      (heq_pv ▸ (hpair ▸ by simp : crossingRight (D a) (D b) ∈ (D a).circle ∩ (D b).circle)).2
    have hL_in : crossingLeft (D a) (D b) ∈ (D c).openDisk :=
      (heq_pv ▸ (hpair ▸ by simp : crossingLeft (D a) (D b) ∈ (D a).circle ∩ (D b).circle)).2
    have ⟨hc1, hc2⟩ := hR.1 a c hac
    have hpc := circle_inter_eq_pair hc1 hc2
    have hR_out : crossingRight (D a) (D c) ∉ (D b).openDisk := fun h => by
      have hm : crossingRight (D a) (D c) ∈ pairVertices D a c b :=
        ⟨hpc ▸ by simp, h⟩
      rw [hvac] at hm; exact hm
    have hL_out : crossingLeft (D a) (D c) ∉ (D b).openDisk := fun h => by
      have hm : crossingLeft (D a) (D c) ∈ pairVertices D a c b :=
        ⟨hpc ▸ by simp, h⟩
      rw [hvac] at hm; exact hm
    exact (reduced_two_arcs_spec hR hab hbc hac).2.2.2.2 hR_in hL_in hR_out hL_out
  have hsub_i := hsub_pair i j k hij hjk hik hvij heik
  have hsub_j := hsub_pair j i k hij.symm hik hjk
    (by rw [pairVertices_symm]; exact hvij) hejk
  have hfr_sub : frontier (overlap2 (D i) (D j)) ⊆ (D k).closed := by
    intro q hq
    have hqm : q ∈ overlap2 (D i) (D j) :=
      ((isClosed_closedBall.inter isClosed_closedBall).frontier_subset) hq
    have hq_nint : q ∉ interior (overlap2 (D i) (D j)) := hq.2
    have hopen_sub : (D i).openDisk ∩ (D j).openDisk ⊆ interior (overlap2 (D i) (D j)) :=
      interior_maximal (fun z hz => ⟨ball_subset_closedBall hz.1, ball_subset_closedBall hz.2⟩)
        (isOpen_ball.inter isOpen_ball)
    rcases (by simpa [Disk.closed, Metric.mem_closedBall] using hqm.1 :
      dist q (D i).center ≤ (D i).radius).eq_or_lt with hi' | hi'
    · exact ball_subset_closedBall (hsub_i ⟨hi', hqm.2⟩)
    rcases (by simpa [Disk.closed, Metric.mem_closedBall] using hqm.2 :
      dist q (D j).center ≤ (D j).radius).eq_or_lt with hj' | hj'
    · exact ball_subset_closedBall (hsub_j ⟨hj', hqm.1⟩)
    exact (hq_nint (hopen_sub ⟨hi', hj'⟩)).elim
  have hne_int : (interior (overlap2 (D i) (D j))).Nonempty := by
    have ⟨h1, h2⟩ := hR.1 i j hij
    have hpair := circle_inter_eq_pair h1 h2
    have hpm : crossingLeft (D i) (D j) ∈ (D i).circle ∩ (D j).circle := hpair ▸ by simp
    obtain ⟨w, hw⟩ := inward_bisector_mem_openDisks h2 hpm.1 hpm.2
    let ε := min (D i).radius (D j).radius / 2
    have hε_pos : 0 < ε := div_pos (lt_min (D i).radius_pos (D j).radius_pos) (by norm_num)
    have hε_lt : ε < min (D i).radius (D j).radius :=
      half_lt_self (lt_min (D i).radius_pos (D j).radius_pos)
    have ⟨hi', hj'⟩ := hw ε hε_pos hε_lt
    have hopen_sub : (D i).openDisk ∩ (D j).openDisk ⊆ interior (overlap2 (D i) (D j)) :=
      interior_maximal (fun z hz => ⟨ball_subset_closedBall hz.1, ball_subset_closedBall hz.2⟩)
        (isOpen_ball.inter isOpen_ball)
    exact ⟨_, hopen_sub ⟨hi', hj'⟩⟩
  have hconv : Convex ℝ (overlap2 (D i) (D j)) :=
    (convex_closedBall (D i).center (D i).radius).inter
      (convex_closedBall (D j).center (D j).radius)
  have hbnd : Bornology.IsBounded (overlap2 (D i) (D j)) :=
    isBounded_closedBall.subset inter_subset_left
  have hcl : IsClosed (overlap2 (D i) (D j)) := isClosed_closedBall.inter isClosed_closedBall
  have hsub_k : overlap2 (D i) (D j) ⊆ (D k).closed := by
    have hfr_ne : (frontier (overlap2 (D i) (D j))).Nonempty :=
      (isJordanCurve_frontier_of_convex hconv hne_int hbnd).nonempty
    calc overlap2 (D i) (D j)
        = closure (overlap2 (D i) (D j)) := hcl.closure_eq.symm
      _ = filledHull (frontier (overlap2 (D i) (D j))) :=
            (hconv.filledHull_frontier hne_int hbnd).symm
      _ ⊆ closedConvexHull ℝ (frontier (overlap2 (D i) (D j))) :=
            filledHull_subset_closedConvexHull hfr_ne
      _ ⊆ (D k).closed :=
            closedConvexHull_min hfr_sub (convex_closedBall _ _) isClosed_closedBall
  refine ⟨hvs, ?_⟩
  ext z
  simp only [overlap3, overlap2, mem_inter_iff]
  fin_cases i <;> fin_cases j <;> fin_cases k
    <;> first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik |
    (constructor
     · intro hz
       first
       | exact ⟨hz.1.1, hz.1.2⟩ | exact ⟨hz.1.2, hz.1.1⟩
       | exact ⟨hz.1.1, hz.2⟩ | exact ⟨hz.2, hz.1.1⟩
       | exact ⟨hz.1.2, hz.2⟩ | exact ⟨hz.2, hz.1.2⟩
     · intro hz
       have hk := hsub_k hz
       first
       | exact ⟨⟨hz.1, hz.2⟩, hk⟩ | exact ⟨⟨hz.2, hz.1⟩, hk⟩
       | exact ⟨⟨hz.1, hk⟩, hz.2⟩ | exact ⟨⟨hz.2, hk⟩, hz.1⟩
       | exact ⟨⟨hk, hz.1⟩, hz.2⟩ | exact ⟨⟨hk, hz.2⟩, hz.1⟩)

/-- **Paper Proposition, Part 2 (`V = 2` is a lens of one pair)**:
when `V = 2`, both vertices come from a single pair `(i, j)` and
`overlap3 D = overlap2 (D i) (D j)`. -/
theorem proposition_V2_lens {D : Fin 3 → Disk} (hR : ReducedConfig D) (hV : vertexCount D = 2) :
    ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      vertexSet D = pairVertices D i j k ∧
      (pairVertices D i j k).ncard = 2 ∧
      overlap3 D = overlap2 (D i) (D j) := by
  have ⟨hVeq, hv01, hv02, hv12, ha0, ha1, ha2, h0z, h1z, h2z⟩ := reduced_constraints hR
  have hcases :
      ((pairVertices D 0 1 2).ncard = 2 ∧ (pairVertices D 0 2 1).ncard = 0 ∧
        (pairVertices D 1 2 0).ncard = 0) ∨
      ((pairVertices D 0 2 1).ncard = 2 ∧ (pairVertices D 0 1 2).ncard = 0 ∧
        (pairVertices D 1 2 0).ncard = 0) ∨
      ((pairVertices D 1 2 0).ncard = 2 ∧ (pairVertices D 0 1 2).ncard = 0 ∧
        (pairVertices D 0 2 1).ncard = 0) := by omega
  rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have ⟨hvs, hov⟩ := lens_of_pairVertices_two hR (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) h1 h2 h3
    exact ⟨0, 1, 2, by decide, by decide, by decide, hvs, h1, hov⟩
  · have ⟨hvs, hov⟩ := lens_of_pairVertices_two hR (i := 0) (j := 2) (k := 1)
      (by decide) (by decide) (by decide) h1 h2 (by rw [pairVertices_symm]; exact h3)
    exact ⟨0, 2, 1, by decide, by decide, by decide, hvs, h1, hov⟩
  · have ⟨hvs, hov⟩ := lens_of_pairVertices_two hR (i := 1) (j := 2) (k := 0)
      (by decide) (by decide) (by decide) h1 (by rw [pairVertices_symm]; exact h2)
      (by rw [pairVertices_symm]; exact h3)
    exact ⟨1, 2, 0, by decide, by decide, by decide, hvs, h1, hov⟩

/-- **Paper Proposition, Part 3 (`V = 3` is a circular triangle)**:
when `V = 3`, each pair of circles contributes exactly one vertex, and each circle carries
exactly one boundary arc (`arcCount D s = 1`). -/
theorem proposition_V3_triangle {D : Fin 3 → Disk} (hR : ReducedConfig D) (hV : vertexCount D = 3) :
    (pairVertices D 0 1 2).ncard = 1 ∧
      (pairVertices D 0 2 1).ncard = 1 ∧
      (pairVertices D 1 2 0).ncard = 1 ∧
      (∀ s : Fin 3, arcCount D s = 1) := by
  have ⟨hVeq, hv01, hv02, hv12, ha0, ha1, ha2, h0z, h1z, h2z⟩ := reduced_constraints hR
  refine ⟨by omega, by omega, by omega, fun s => ?_⟩
  fin_cases s
  · exact (by omega : arcCount D 0 = 1)
  · exact (by omega : arcCount D 1 = 1)
  · exact (by omega : arcCount D 2 = 1)

/-- **Paper Proposition, Part 4 (`V = 4` is a circular quadrilateral)**:
when `V = 4`, all four vertices lie on a single circle `C_i` (two from `(i, j)` and two from
`(i, k)`), the opposite pair `(j, k)` contributes zero vertices, and `a_i = 2, a_j = a_k = 1`. -/
theorem proposition_V4_quadrilateral {D : Fin 3 → Disk} (hR : ReducedConfig D)
    (hV : vertexCount D = 4) :
    ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      vertexSet D ⊆ (D i).circle ∧
      (pairVertices D i j k).ncard = 2 ∧
      (pairVertices D i k j).ncard = 2 ∧
      pairVertices D j k i = ∅ ∧
      arcCount D i = 2 ∧ arcCount D j = 1 ∧ arcCount D k = 1 := by
  have ⟨hVeq, hv01, hv02, hv12, ha0, ha1, ha2, h0z, h1z, h2z⟩ := reduced_constraints hR
  have hcases :
      ((pairVertices D 0 1 2).ncard = 2 ∧ (pairVertices D 0 2 1).ncard = 2 ∧
        (pairVertices D 1 2 0).ncard = 0 ∧ arcCount D 0 = 2 ∧ arcCount D 1 = 1 ∧
        arcCount D 2 = 1) ∨
      ((pairVertices D 0 1 2).ncard = 2 ∧ (pairVertices D 1 2 0).ncard = 2 ∧
        (pairVertices D 0 2 1).ncard = 0 ∧ arcCount D 1 = 2 ∧ arcCount D 0 = 1 ∧
        arcCount D 2 = 1) ∨
      ((pairVertices D 0 2 1).ncard = 2 ∧ (pairVertices D 1 2 0).ncard = 2 ∧
        (pairVertices D 0 1 2).ncard = 0 ∧ arcCount D 2 = 2 ∧ arcCount D 0 = 1 ∧
        arcCount D 1 = 1) := by omega
  rcases hcases with ⟨h01, h02, h12, ha0', ha1', ha2'⟩ |
      ⟨h01, h12, h02, ha1', ha0', ha2'⟩ |
      ⟨h02, h12, h01, ha2', ha0', ha1'⟩
  · have he : pairVertices D 1 2 0 = ∅ :=
      (Set.ncard_eq_zero (pairVertices_finite hR (by decide))).mp h12
    refine ⟨0, 1, 2, by decide, by decide, by decide, ?_, h01, h02, he, ha0', ha1', ha2'⟩
    rintro z ((⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩) | h)
    · exact h
    · exact h
    · rw [he] at h; exact h.elim
  · have he : pairVertices D 0 2 1 = ∅ :=
      (Set.ncard_eq_zero (pairVertices_finite hR (by decide))).mp h02
    refine ⟨1, 0, 2, by decide, by decide, by decide, ?_,
      by rw [pairVertices_symm]; exact h01, h12, he, ha1', ha0', ha2'⟩
    rintro z ((⟨⟨_, h⟩, _⟩ | h) | ⟨⟨h, _⟩, _⟩)
    · exact h
    · rw [he] at h; exact h.elim
    · exact h
  · have he : pairVertices D 0 1 2 = ∅ :=
      (Set.ncard_eq_zero (pairVertices_finite hR (by decide))).mp h01
    refine ⟨2, 0, 1, by decide, by decide, by decide, ?_,
      by rw [pairVertices_symm]; exact h02, by rw [pairVertices_symm]; exact h12,
      he, ha2', ha0', ha1'⟩
    rintro z ((h | ⟨⟨_, h⟩, _⟩) | ⟨⟨_, h⟩, _⟩)
    · rw [he] at h; exact h.elim
    · exact h
    · exact h

/-! ### Five-topology classification -/

/-- The five possible topological outcomes for a non-degenerate three-disc configuration
(Paper Sect. 2.1, Fig. 1). -/
inductive OverlapTopology
  | empty
  | disk
  | lens
  | triangle
  | quadrilateral
  deriving DecidableEq, Repr

private lemma classify_pair {D : Fin 3 → Disk} (hnoTan : ∀ i j : Fin 3, i ≠ j →
      dist (D i).center (D j).center ≠ (D i).radius + (D j).radius ∧
      dist (D i).center (D j).center ≠ |(D i).radius - (D j).radius|)
    {a b : Fin 3} (hab : a ≠ b) (heq : overlap3 D = overlap2 (D a) (D b)) :
    (overlap3 D = ∅) ∨
    (∃ i : Fin 3, overlap3 D = (D i).closed) ∨
    (∃ i j : Fin 3, i ≠ j ∧
      |(D i).radius - (D j).radius| < dist (D i).center (D j).center ∧
      dist (D i).center (D j).center < (D i).radius + (D j).radius ∧
      overlap3 D = overlap2 (D i) (D j)) := by
  have ⟨hne_add, hne_sub⟩ := hnoTan a b hab
  rcases lt_or_gt_of_ne hne_add with hlt_add | hgt_add
  · rcases lt_or_gt_of_ne hne_sub with hlt_sub | hgt_sub
    · right; left
      rcases le_total (D a).radius (D b).radius with hle | hle
      · rw [abs_of_nonpos (by linarith)] at hlt_sub
        refine ⟨a, ?_⟩
        rw [heq, containment_overlap2 (by linarith)]
      · rw [abs_of_nonneg (by linarith)] at hlt_sub
        refine ⟨b, ?_⟩
        rw [heq, show overlap2 (D a) (D b) = overlap2 (D b) (D a) from Set.inter_comm _ _,
          containment_overlap2 (by rw [dist_comm]; linarith)]
    · right; right
      exact ⟨a, b, hab, hgt_sub, hlt_add, heq⟩
  · left
    rw [heq, disjoint_overlap2_of_lt hgt_add]

/-- **Five-topology classification theorem**: every three-disc configuration without tangencies
or triple points realizes one of the five topologies (empty, full disc, lens, circular triangle,
circular quadrilateral). -/
theorem five_topologies_classification (D : Fin 3 → Disk)
    (hnoTan : ∀ i j : Fin 3, i ≠ j →
      dist (D i).center (D j).center ≠ (D i).radius + (D j).radius ∧
      dist (D i).center (D j).center ≠ |(D i).radius - (D j).radius|)
    (hnoTrip : NoTriplePoint D) :
    (overlap3 D = ∅) ∨
    (∃ i : Fin 3, overlap3 D = (D i).closed) ∨
    (∃ i j : Fin 3, i ≠ j ∧
      |(D i).radius - (D j).radius| < dist (D i).center (D j).center ∧
      dist (D i).center (D j).center < (D i).radius + (D j).radius ∧
      overlap3 D = overlap2 (D i) (D j)) ∨
    (ReducedConfig D ∧ vertexCount D = 3) ∨
    (ReducedConfig D ∧ vertexCount D = 4) := by
  have lift3 {P} (h : (overlap3 D = ∅) ∨ (∃ i : Fin 3, overlap3 D = (D i).closed) ∨
      (∃ i j : Fin 3, i ≠ j ∧
        |(D i).radius - (D j).radius| < dist (D i).center (D j).center ∧
        dist (D i).center (D j).center < (D i).radius + (D j).radius ∧
        overlap3 D = overlap2 (D i) (D j))) :
      (overlap3 D = ∅) ∨ (∃ i : Fin 3, overlap3 D = (D i).closed) ∨
      (∃ i j : Fin 3, i ≠ j ∧
        |(D i).radius - (D j).radius| < dist (D i).center (D j).center ∧
        dist (D i).center (D j).center < (D i).radius + (D j).radius ∧
        overlap3 D = overlap2 (D i) (D j)) ∨ P :=
    h.elim Or.inl fun h => Or.inr (h.elim Or.inl fun h => Or.inr (Or.inl h))
  -- Check each unordered pair (0,1), (0,2), (1,2)
  have hpair_check {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (hsep : overlap3 D = (D a).closed ∩ (D b).closed ∩ (D c).closed) :
      (|(D a).radius - (D b).radius| < dist (D a).center (D b).center ∧
        dist (D a).center (D b).center < (D a).radius + (D b).radius) ∨
      (overlap3 D = ∅) ∨
      (∃ i : Fin 3, overlap3 D = (D i).closed) ∨
      (∃ i j : Fin 3, i ≠ j ∧
        |(D i).radius - (D j).radius| < dist (D i).center (D j).center ∧
        dist (D i).center (D j).center < (D i).radius + (D j).radius ∧
        overlap3 D = overlap2 (D i) (D j)) := by
    have ⟨hne_add, hne_sub⟩ := hnoTan a b hab
    rcases lt_or_gt_of_ne hne_add with hlt_add | hgt_add
    · rcases lt_or_gt_of_ne hne_sub with hlt_sub | hgt_sub
      · right
        rcases le_total (D a).radius (D b).radius with hle | hle
        · rw [abs_of_nonpos (by linarith)] at hlt_sub
          exact classify_pair hnoTan hac
            (by rw [hsep, containment_drop (by linarith)]; rfl)
        · rw [abs_of_nonneg (by linarith)] at hlt_sub
          exact classify_pair hnoTan hbc
            (by rw [hsep, Set.inter_comm (D a).closed (D b).closed,
                  containment_drop (by rw [dist_comm]; linarith)]; rfl)
      · left; exact ⟨hgt_sub, hlt_add⟩
    · right; left
      rw [hsep]
      have hd := disjoint_overlap2_of_lt hgt_add
      change overlap2 (D a) (D b) ∩ (D c).closed = ∅
      rw [hd, Set.empty_inter]
  rcases hpair_check (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) rfl with
    h01 | hrest
  · rcases hpair_check (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide)
      (by ext z; simp [overlap3]; tauto) with h02 | hrest
    · rcases hpair_check (a := 1) (b := 2) (c := 0) (by decide) (by decide) (by decide)
        (by ext z; simp [overlap3]; tauto) with h12 | hrest
      · -- All three pairs cross: ReducedConfig D
        have hpw : PairwiseCrossing D := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
          · exact h01
          · exact h02
          · exact ⟨by rw [abs_sub_comm, dist_comm]; exact h01.1,
                   by rw [dist_comm, add_comm]; exact h01.2⟩
          · exact h12
          · exact ⟨by rw [abs_sub_comm, dist_comm]; exact h02.1,
                   by rw [dist_comm, add_comm]; exact h02.2⟩
          · exact ⟨by rw [abs_sub_comm, dist_comm]; exact h12.1,
                   by rw [dist_comm, add_comm]; exact h12.2⟩
        have hR : ReducedConfig D := ⟨hpw, hnoTrip⟩
        rcases proposition_vertexCount hR with h0 | h2 | h3 | h4
        · left; exact (vertexCount_eq_zero_iff hR).mp h0
        · obtain ⟨i, j, _, hij, _, _, _, _, hov⟩ := proposition_V2_lens hR h2
          right; right; left
          exact ⟨i, j, hij, (hpw i j hij).1, (hpw i j hij).2, hov⟩
        · right; right; right; left; exact ⟨hR, h3⟩
        · right; right; right; right; exact ⟨hR, h4⟩
      · exact lift3 hrest
    · exact lift3 hrest
  · exact lift3 hrest

end Reuleaux
