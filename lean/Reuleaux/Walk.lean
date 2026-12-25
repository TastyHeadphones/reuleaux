import Reuleaux.Defs
import Reuleaux.Crossings
import Reuleaux.ArcGeometry
import Reuleaux.Topology
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

/-!
# Directed Boundary Walk: Unique Outgoing Arcs and Single CCW Cycle

Proves Item 6b (Paper Sect. 2.2, L189–206; `core.py:378–499`):
* Constant membership lemma: an open CCW arc of `C_s` containing no crossing with `C_j` lies
  entirely in `openDisk D_j` iff its midpoint does.
* Unique outgoing boundary arc theorem: in any reduced non-degenerate configuration, every vertex
  `u ∈ vertexSet D` has a unique outgoing arc `u → v` on a shared circle `C_s` satisfying the
  no-crossing span test and strict-inside midpoint test.
* Single CCW cycle theorem: following the unique successors from any vertex visits every vertex
  exactly once and closes into a `BoundaryCycle D (vertexCount D)` whose piecewise circular-arc
  parametrisation is `AbsolutelyContinuousOnInterval`, simple closed, and traces
  `frontier (overlap3 D)`.
* Specialised fast-path characterisations for `V = 3` and `V = 4` (Paper Sect. 2.2, L202–206).
-/

noncomputable section

open MeasureTheory Metric Set Real TauCeti

namespace Reuleaux

/-- The boundary-walk selection predicate (Paper Sect. 2.2, L193–196; `core.py:384–452`):
`u → v` along circle `C_s` is a valid outgoing boundary arc iff `u, v` are distinct vertices on
`C_s`, no other pairwise crossing of `C_s` lies in the open CCW span `openCCWArc (D s) u v`, and
its midpoint lies strictly inside both other discs. -/
def IsBoundaryArcStep (D : Fin 3 → Disk) (s : Fin 3) (u v : ℂ) : Prop :=
  u ∈ vertexSet D ∧ v ∈ vertexSet D ∧ u ≠ v ∧
    u ∈ (D s).circle ∧ v ∈ (D s).circle ∧
    (∀ j : Fin 3, j ≠ s → ∀ q ∈ (D s).circle ∩ (D j).circle, q ∉ openCCWArc (D s) u v) ∧
    (∀ j : Fin 3, j ≠ s → arcMidpoint (D s) u v ∈ (D j).openDisk)

/-! ### Local circle and angle helpers -/

private lemma sub_norm_of_mem_circle' {D : Disk} {z : ℂ} (hz : z ∈ D.circle) :
    ‖z - D.center‖ = D.radius := by
  simpa [Disk.circle, Metric.mem_sphere, dist_eq_norm] using hz

private lemma sub_ne_zero_of_mem_circle' {D : Disk} {z : ℂ} (hz : z ∈ D.circle) :
    z - D.center ≠ 0 := by
  intro h
  have := sub_norm_of_mem_circle' hz
  rw [h, norm_zero] at this
  linarith [D.radius_pos]

private lemma arcAngle_lt_two_pi {D : Disk} {u v : ℂ}
    (hu : u ∈ D.circle) (hv : v ∈ D.circle) (huv : u ≠ v) :
    arcAngle (u - D.center) (v - D.center) < 2 * Real.pi := by
  linarith [arcAngle_add_symm hu hv huv, arcAngle_pos (v - D.center) (u - D.center)]

private lemma angle_eq_of_exp_eq' {θ₁ θ₂ : ℝ}
    (h10 : 0 ≤ θ₁) (h11 : θ₁ < 2 * Real.pi) (h20 : 0 ≤ θ₂) (h21 : θ₂ < 2 * Real.pi)
    (heq : Complex.exp (Complex.I * (θ₁ : ℂ)) = Complex.exp (Complex.I * (θ₂ : ℂ))) :
    θ₁ = θ₂ := by
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.intCast_im, Complex.mul_re, Complex.intCast_re,
    Complex.re_ofNat, zero_mul, one_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero] at him
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_eq : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt hlt)
      nlinarith
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
      nlinarith
  rw [hk_eq] at him
  simpa using him

private lemma circle_exists_angle' {D : Disk} {a z : ℂ}
    (ha : a ∈ D.circle) (hz : z ∈ D.circle) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * Real.pi ∧
      z = D.center + (a - D.center) * Complex.exp (Complex.I * (θ : ℂ)) := by
  by_cases h : z = a
  · exact ⟨0, le_rfl, by positivity, by simp [h]⟩
  · exact ⟨arcAngle (a - D.center) (z - D.center),
      (arcAngle_pos _ _).le, arcAngle_lt_two_pi ha hz (Ne.symm h),
      end_eq_of_mem_circle ha hz⟩

private lemma mem_arc_iff_angle' {D : Disk} {a₁ u v : ℂ} {β₁ β₂ θ : ℝ}
    (_ha₁ : a₁ ∈ D.circle) (hu : u ∈ D.circle) (hv : v ∈ D.circle) (huv : u ≠ v)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 2 * Real.pi)
    (hβ10 : 0 ≤ β₁) (hβ11 : β₁ < 2 * Real.pi)
    (hβ20 : 0 ≤ β₂) (hβ21 : β₂ < 2 * Real.pi)
    (hu_eq : u = D.center + (a₁ - D.center) * Complex.exp (Complex.I * (β₁ : ℂ)))
    (hv_eq : v = D.center + (a₁ - D.center) * Complex.exp (Complex.I * (β₂ : ℂ))) :
    let z := D.center + (a₁ - D.center) * Complex.exp (Complex.I * (θ : ℂ))
    (z ∈ openCCWArc D u v ↔
      if β₁ < β₂ then β₁ < θ ∧ θ < β₂ else β₁ < θ ∨ θ < β₂) ∧
    (z ∈ closedCCWArc D u v ↔
      if β₁ < β₂ then β₁ ≤ θ ∧ θ ≤ β₂ else β₁ ≤ θ ∨ θ ≤ β₂) := by
  dsimp only
  set z := D.center + (a₁ - D.center) * Complex.exp (Complex.I * (θ : ℂ))
  have hu_ne : u - D.center ≠ 0 := sub_ne_zero_of_mem_circle' hu
  have hβ_ne : β₁ ≠ β₂ := fun h => huv (by rw [hu_eq, hv_eq, h])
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
      rw [this]; exact arcAngle_mul_exp hu_ne (by linarith) (by linarith)
    · push Not at hlt
      have hgt : β₂ < β₁ := lt_of_le_of_ne hlt hβ_ne.symm
      have : v - D.center =
          (u - D.center) * Complex.exp (Complex.I * ((β₂ - β₁ + 2 * Real.pi : ℝ) : ℂ)) := by
        have := hrel_add β₂; rw [← hv_eq] at this; linear_combination this
      rw [this]; exact arcAngle_mul_exp hu_ne (by linarith) (by linarith)
  have huniq {α₁ α₂ : ℝ} (h10 : 0 ≤ α₁) (h11 : α₁ < 2 * Real.pi)
      (h20 : 0 ≤ α₂) (h21 : α₂ < 2 * Real.pi)
      (heq : D.center + (u - D.center) * Complex.exp (Complex.I * (α₁ : ℂ)) =
        D.center + (u - D.center) * Complex.exp (Complex.I * (α₂ : ℂ))) : α₁ = α₂ := by
    have hmul : (u - D.center) * Complex.exp (Complex.I * (α₁ : ℂ)) =
        (u - D.center) * Complex.exp (Complex.I * (α₂ : ℂ)) := by linear_combination heq
    exact angle_eq_of_exp_eq' h10 h11 h20 h21 (mul_left_cancel₀ hu_ne hmul)
  have hΔ_lt : arcAngle (u - D.center) (v - D.center) < 2 * Real.pi :=
    arcAngle_lt_two_pi hu hv huv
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

private lemma fin3_other_ne {s : Fin 3} :
    ∃ j k : Fin 3, s ≠ j ∧ j ≠ k ∧ s ≠ k ∧ (∀ i : Fin 3, i = s ∨ i = j ∨ i = k) := by
  fin_cases s
  · exact ⟨1, 2, by decide, by decide, by decide, fun i => by fin_cases i <;> simp⟩
  · exact ⟨0, 2, by decide, by decide, by decide, fun i => by fin_cases i <;> simp⟩
  · exact ⟨0, 1, by decide, by decide, by decide, fun i => by fin_cases i <;> simp⟩

private lemma fin3_third_eq {s j k i : Fin 3} (hsj : s ≠ j) (hjk : j ≠ k) (hsk : s ≠ k)
    (his : i ≠ s) : i = j ∨ i = k := by
  fin_cases s <;> fin_cases j <;> fin_cases k <;> fin_cases i <;> simp_all

private lemma mem_circle_of_rot {D : Disk} {a : ℂ} (ha : a ∈ D.circle) (θ : ℝ) :
    D.center + (a - D.center) * Complex.exp (Complex.I * (θ : ℂ)) ∈ D.circle := by
  rw [Disk.circle, Metric.mem_sphere, Complex.dist_eq, add_sub_cancel_left, norm_mul,
    sub_norm_of_mem_circle' ha, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma pairVertices_symm' (D : Fin 3 → Disk) (i j k : Fin 3) :
    pairVertices D i j k = pairVertices D j i k := by
  ext z; simp only [pairVertices, mem_inter_iff]; tauto

private lemma circle_inter_vertexSet_eq' {D : Fin 3 → Disk} {i j k : Fin 3}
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

/-! ### Theorem 1: Constant membership along crossing-free arcs -/

/-- **Constant membership along an open crossing-free arc** (Paper Sect. 2.2, L190–192):
if `openCCWArc (D s) u v` contains no point of `C_s ∩ C_j`, then its midpoint lies in
`(D j).openDisk` iff the entire open arc is contained in `(D j).openDisk`. -/
theorem openCCWArc_subset_openDisk_iff_midpoint {D : Fin 3 → Disk} {s j : Fin 3} {u v : ℂ}
    (hu : u ∈ (D s).circle) (hv : v ∈ (D s).circle) (huv : u ≠ v)
    (hno : ∀ q ∈ (D s).circle ∩ (D j).circle, q ∉ openCCWArc (D s) u v) :
    openCCWArc (D s) u v ⊆ (D j).openDisk ↔ arcMidpoint (D s) u v ∈ (D j).openDisk := by
  constructor
  · intro hsub
    exact hsub (arcMidpoint_mem_openCCWArc hu hv huv)
  · intro hmid z hz
    set Δ := arcAngle (u - (D s).center) (v - (D s).center)
    have hΔ_pos : 0 < Δ := arcAngle_pos _ _
    let γ : ℝ → ℂ := fun θ =>
      (D s).center + (u - (D s).center) * Complex.exp (Complex.I * (θ : ℂ))
    let f : ℝ → ℝ := fun θ => dist (γ θ) (D j).center - (D j).radius
    have hγ_cont : Continuous γ := by fun_prop
    have hf_cont : Continuous f := (hγ_cont.dist continuous_const).sub continuous_const
    have hf_mid_neg : f (Δ / 2) < 0 := by
      have hm : γ (Δ / 2) = arcMidpoint (D s) u v :=
        (arcMidpoint_eq_half_angle hu hv huv).symm
      change dist (γ (Δ / 2)) (D j).center - (D j).radius < 0
      rw [hm]
      have : dist (arcMidpoint (D s) u v) (D j).center < (D j).radius := hmid
      linarith
    have hf_ne : ∀ θ ∈ Ioo 0 Δ, f θ ≠ 0 := by
      intro θ hθ hzero
      have heq : dist (γ θ) (D j).center = (D j).radius := by
        change dist (γ θ) (D j).center - (D j).radius = 0 at hzero; linarith
      exact hno (γ θ) ⟨mem_circle_of_rot hu θ, heq⟩ ⟨θ, hθ.1, hθ.2, rfl⟩
    obtain ⟨θ, hθ0, hθ1, hz_eq⟩ := hz
    have hf_neg : f θ < 0 := by
      by_contra hge
      push Not at hge
      have hpos : 0 < f θ := lt_of_le_of_ne hge (hf_ne θ ⟨hθ0, hθ1⟩).symm
      have hsub : uIcc (Δ / 2) θ ⊆ Ioo 0 Δ := by
        intro t ht
        rw [mem_uIcc] at ht
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      have h0_mem : (0 : ℝ) ∈ f '' uIcc (Δ / 2) θ := by
        rcases le_total (Δ / 2) θ with hle | hle
        · rw [uIcc_of_le hle]
          exact intermediate_value_Icc hle hf_cont.continuousOn ⟨hf_mid_neg.le, hpos.le⟩
        · rw [uIcc_of_ge hle]
          exact intermediate_value_Icc' hle hf_cont.continuousOn ⟨hf_mid_neg.le, hpos.le⟩
      obtain ⟨c, hc_mem, hc_eq⟩ := h0_mem
      exact hf_ne c (hsub hc_mem) hc_eq
    change dist z (D j).center < (D j).radius
    rw [hz_eq]
    change dist (γ θ) (D j).center - (D j).radius < 0 at hf_neg
    linarith

/-! ### Theorem 2: Boundary arcs lie on `frontier (overlap3 D)` -/

private lemma mem_frontier_overlap3_of_circle_inter_openDisks {D : Fin 3 → Disk} {s : Fin 3}
    {z : ℂ} (hs : z ∈ (D s).circle) (hother : ∀ j : Fin 3, j ≠ s → z ∈ (D j).openDisk) :
    z ∈ frontier (overlap3 D) := by
  have hz_mem : z ∈ overlap3 D := by
    have hmem (i : Fin 3) : z ∈ (D i).closed := by
      by_cases h : i = s
      · subst h; exact sphere_subset_closedBall hs
      · exact ball_subset_closedBall (hother i h)
    exact ⟨⟨hmem 0, hmem 1⟩, hmem 2⟩
  refine ⟨subset_closure hz_mem, ?_⟩
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨ε, hε, hball⟩ := hint
  set r := (D s).radius
  have hr : 0 < r := (D s).radius_pos
  let t : ℝ := ε / (2 * r)
  have ht_pos : 0 < t := by positivity
  let w : ℂ := z + (t : ℂ) * (z - (D s).center)
  have hz_norm : ‖z - (D s).center‖ = r := sub_norm_of_mem_circle' hs
  have hw_dist : dist w z < ε := by
    rw [Complex.dist_eq, show w - z = (t : ℂ) * (z - (D s).center) by ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hz_norm]
    have : t * r = ε / 2 := by simp only [t]; field_simp
    linarith
  have hw_in : w ∈ overlap3 D := hball hw_dist
  have hw_s : w ∈ (D s).closed := by
    fin_cases s
    · exact hw_in.1.1
    · exact hw_in.1.2
    · exact hw_in.2
  have hw_le : dist w (D s).center ≤ r := hw_s
  have hw_gt : r < dist w (D s).center := by
    rw [Complex.dist_eq, show w - (D s).center = ((1 + t : ℝ) : ℂ) * (z - (D s).center) by
      push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hz_norm]
    nlinarith
  linarith

/-- Every boundary arc step lies on `frontier (overlap3 D)`. -/
theorem closedCCWArc_subset_frontier_of_step {D : Fin 3 → Disk} (_hR : ReducedConfig D)
    {s : Fin 3} {u v : ℂ} (hstep : IsBoundaryArcStep D s u v) :
    closedCCWArc (D s) u v ⊆ frontier (overlap3 D) := by
  obtain ⟨_, _, huv, hu, hv, hno, hmid⟩ := hstep
  have hopen_sub : openCCWArc (D s) u v ⊆ frontier (overlap3 D) := fun z hz => by
    have hzs : z ∈ (D s).circle := by
      obtain ⟨θ, _, _, rfl⟩ := hz; exact mem_circle_of_rot hu θ
    refine mem_frontier_overlap3_of_circle_inter_openDisks hzs fun j hjs => ?_
    exact (openCCWArc_subset_openDisk_iff_midpoint hu hv huv (hno j hjs)).mpr (hmid j hjs) hz
  set Δ := arcAngle (u - (D s).center) (v - (D s).center)
  have hΔ_pos : 0 < Δ := arcAngle_pos _ _
  let γ : ℝ → ℂ := fun θ =>
    (D s).center + (u - (D s).center) * Complex.exp (Complex.I * (θ : ℂ))
  have hγ_cont : Continuous γ := by fun_prop
  rintro z ⟨θ, hθ0, hθ1, rfl⟩
  by_cases h0 : θ = 0
  · subst h0
    let seq : ℕ → ℝ := fun n => Δ / ((n : ℝ) + 2)
    have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds 0) := by
      have : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 2
          tendsto_natCast_atTop_atTop)
      simpa only [seq, div_eq_mul_inv, mul_zero] using this.const_mul Δ
    have hmem : ∀ n : ℕ, γ (seq n) ∈ frontier (overlap3 D) := fun n => by
      have hpos : 0 < seq n := div_pos hΔ_pos (by positivity)
      have hlt : seq n < Δ := by
        rw [show seq n = Δ / ((n : ℝ) + 2) from rfl]
        exact div_lt_self hΔ_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact hopen_sub ⟨seq n, hpos, hlt, rfl⟩
    exact isClosed_frontier.mem_of_tendsto (hγ_cont.continuousAt.tendsto.comp hseq_tend)
      (Filter.Eventually.of_forall hmem)
  · by_cases h1 : θ = Δ
    · subst h1
      let seq : ℕ → ℝ := fun n => Δ - Δ / ((n : ℝ) + 2)
      have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds Δ) := by
        have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 2
            tendsto_natCast_atTop_atTop)
        have hdiv : Filter.Tendsto (fun n : ℕ => Δ / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
          simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul Δ
        simpa only [seq, sub_zero] using tendsto_const_nhds.sub hdiv
      have hmem : ∀ n : ℕ, γ (seq n) ∈ frontier (overlap3 D) := fun n => by
        have hdp : 0 < Δ / ((n : ℝ) + 2) := div_pos hΔ_pos (by positivity)
        have hdl : Δ / ((n : ℝ) + 2) < Δ :=
          div_lt_self hΔ_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact hopen_sub ⟨seq n, by linarith, by linarith, rfl⟩
      exact isClosed_frontier.mem_of_tendsto (hγ_cont.continuousAt.tendsto.comp hseq_tend)
        (Filter.Eventually.of_forall hmem)
    · exact hopen_sub ⟨θ, lt_of_le_of_ne hθ0 (Ne.symm h0), lt_of_le_of_ne hθ1 h1, rfl⟩

/-! ### Exact 6-case characterisation of boundary arc steps on a circle `C_s` -/

private structure CircleStepSpec (D : Fin 3 → Disk) (s j k : Fin 3) : Prop where
  endpoints : ∀ u v : ℂ, IsBoundaryArcStep D s u v →
    (u = crossingRight (D s) (D j) ∨ u = crossingRight (D s) (D k)) ∧
    (v = crossingLeft (D s) (D j) ∨ v = crossingLeft (D s) (D k))
  existsUnique_of_entry : ∀ u ∈ vertexSet D,
    (u = crossingRight (D s) (D j) ∨ u = crossingRight (D s) (D k)) →
    ∃! v : ℂ, IsBoundaryArcStep D s u v
  not_step_of_exit : ∀ u : ℂ,
    (u = crossingLeft (D s) (D j) ∨ u = crossingLeft (D s) (D k)) →
    ∀ v : ℂ, ¬ IsBoundaryArcStep D s u v
  circle_inter_overlap3_eq : (D s).circle ∩ overlap3 D =
    ⋃ p ∈ {p : ℂ × ℂ | IsBoundaryArcStep D s p.1 p.2}, closedCCWArc (D s) p.1 p.2
  openArc_disjoint : ∀ u₁ v₁ u₂ v₂ : ℂ,
    IsBoundaryArcStep D s u₁ v₁ → IsBoundaryArcStep D s u₂ v₂ → u₁ ≠ u₂ →
    Disjoint (openCCWArc (D s) u₁ v₁) (openCCWArc (D s) u₂ v₂)
  no_vertex_in_openArc : ∀ u v : ℂ, IsBoundaryArcStep D s u v →
    ∀ w ∈ vertexSet D, w ∉ openCCWArc (D s) u v
  card2_exists : ((D s).circle ∩ vertexSet D).ncard = 2 →
    ∃ u v : ℂ, u ≠ v ∧ (D s).circle ∩ vertexSet D = {u, v} ∧
      IsBoundaryArcStep D s u v ∧ ¬ IsBoundaryArcStep D s v u
  card4_steps : ((D s).circle ∩ vertexSet D).ncard = 4 →
    IsBoundaryArcStep D s (crossingRight (D s) (D j)) (crossingLeft (D s) (D k)) ∧
    IsBoundaryArcStep D s (crossingRight (D s) (D k)) (crossingLeft (D s) (D j))

private lemma circle_card_of_two_eq {s : Disk} {V : Set ℂ} {u v : ℂ}
    (hne : u ≠ v) (hmem : ∀ z, z ∈ s.circle ∩ V ↔ z = u ∨ z = v) :
    (s.circle ∩ V).ncard = 2 := by
  have heq : s.circle ∩ V = {u, v} := by ext z; simpa using hmem z
  rw [heq, Set.ncard_pair hne]

private lemma circle_card_of_four_eq {s : Disk} {V : Set ℂ} {x₁ x₂ x₃ x₄ : ℂ}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (hmem : ∀ z, z ∈ s.circle ∩ V ↔ z = x₁ ∨ z = x₂ ∨ z = x₃ ∨ z = x₄) :
    (s.circle ∩ V).ncard = 4 := by
  have heq : s.circle ∩ V = {x₁, x₂, x₃, x₄} := by ext z; simpa using hmem z
  rw [heq, Set.ncard_insert_of_notMem (by simp [h12, h13, h14]),
    Set.ncard_insert_of_notMem (by simp [h23, h24]), Set.ncard_pair h34]

private lemma circle_card_zero_of_empty {s : Disk} {V : Set ℂ}
    (hmem : ∀ z, z ∉ s.circle ∩ V) : (s.circle ∩ V).ncard = 0 := by
  have heq : s.circle ∩ V = ∅ := Set.eq_empty_of_forall_notMem hmem
  rw [heq, Set.ncard_empty]

private lemma circle_step_spec {D : Fin 3 → Disk} (hR : ReducedConfig D)
    {s j k : Fin 3} (hsj : s ≠ j) (hjk : j ≠ k) (hsk : s ≠ k) :
    CircleStepSpec D s j k := by
  have ⟨hsj1, hsj2⟩ := hR.1 s j hsj
  have ⟨hsk1, hsk2⟩ := hR.1 s k hsk
  set a₁ := crossingRight (D s) (D j)
  set a₂ := crossingLeft (D s) (D j)
  set b₁ := crossingRight (D s) (D k)
  set b₂ := crossingLeft (D s) (D k)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpair_j := circle_inter_eq_pair hsj1 hsj2
  have hpair_k := circle_inter_eq_pair hsk1 hsk2
  have ha1_m : a₁ ∈ (D s).circle ∩ (D j).circle := by rw [hpair_j]; exact Or.inr rfl
  have ha2_m : a₂ ∈ (D s).circle ∩ (D j).circle := by rw [hpair_j]; exact Or.inl rfl
  have hb1_m : b₁ ∈ (D s).circle ∩ (D k).circle := by rw [hpair_k]; exact Or.inr rfl
  have hb2_m : b₂ ∈ (D s).circle ∩ (D k).circle := by rw [hpair_k]; exact Or.inl rfl
  have ha12 : a₁ ≠ a₂ := (crossingLeft_ne_crossingRight hsj1 hsj2).symm
  have hb12 : b₁ ≠ b₂ := (crossingLeft_ne_crossingRight hsk1 hsk2).symm
  have hne_ab {a b : ℂ} (ha : a ∈ (D s).circle ∩ (D j).circle)
      (hb : b ∈ (D s).circle ∩ (D k).circle) : a ≠ b :=
    fun h => hR.2 s j k hsj hjk hsk a ha.1 ha.2 (h ▸ hb.2)
  have ha1b1 : a₁ ≠ b₁ := hne_ab ha1_m hb1_m
  have ha1b2 : a₁ ≠ b₂ := hne_ab ha1_m hb2_m
  have ha2b1 : a₂ ≠ b₁ := hne_ab ha2_m hb1_m
  have ha2b2 : a₂ ≠ b₂ := hne_ab ha2_m hb2_m
  have ⟨hAj_c, hAj_o⟩ := circle_inter_disk_eq_closedCCWArc hsj1 hsj2
  have ⟨hAk_c, hAk_o⟩ := circle_inter_disk_eq_closedCCWArc hsk1 hsk2
  let p : ℝ → ℂ := fun θ =>
    (D s).center + (a₁ - (D s).center) * Complex.exp (Complex.I * (θ : ℂ))
  have hp_mem (θ : ℝ) : p θ ∈ (D s).circle := mem_circle_of_rot ha1_m.1 θ
  have hp_inj {φ₁ φ₂ : ℝ} (h10 : 0 ≤ φ₁) (h11 : φ₁ < 2 * Real.pi)
      (h20 : 0 ≤ φ₂) (h21 : φ₂ < 2 * Real.pi) (heq : p φ₁ = p φ₂) : φ₁ = φ₂ :=
    angle_eq_of_exp_eq' h10 h11 h20 h21
      (mul_left_cancel₀ (sub_ne_zero_of_mem_circle' ha1_m.1) (by linear_combination heq))
  set α : ℝ := arcAngle (a₁ - (D s).center) (a₂ - (D s).center)
  set β₁ : ℝ := arcAngle (a₁ - (D s).center) (b₁ - (D s).center)
  set β₂ : ℝ := arcAngle (a₁ - (D s).center) (b₂ - (D s).center)
  have hα0 : 0 < α := arcAngle_pos _ _
  have hα1 : α < 2 * Real.pi := arcAngle_lt_two_pi ha1_m.1 ha2_m.1 ha12
  have hβ10 : 0 < β₁ := arcAngle_pos _ _
  have hβ11 : β₁ < 2 * Real.pi := arcAngle_lt_two_pi ha1_m.1 hb1_m.1 ha1b1
  have hβ20 : 0 < β₂ := arcAngle_pos _ _
  have hβ21 : β₂ < 2 * Real.pi := arcAngle_lt_two_pi ha1_m.1 hb2_m.1 ha1b2
  have ha1_eq : a₁ = p 0 := by simp [p]
  have ha2_eq : a₂ = p α := end_eq_of_mem_circle ha1_m.1 ha2_m.1
  have hb1_eq : b₁ = p β₁ := end_eq_of_mem_circle ha1_m.1 hb1_m.1
  have hb2_eq : b₂ = p β₂ := end_eq_of_mem_circle ha1_m.1 hb2_m.1
  have hαβ₁ : α ≠ β₁ := fun h => ha2b1 (by rw [ha2_eq, hb1_eq, h])
  have hαβ₂ : α ≠ β₂ := fun h => ha2b2 (by rw [ha2_eq, hb2_eq, h])
  have hβ₁β₂ : β₁ ≠ β₂ := fun h => hb12 (by rw [hb1_eq, hb2_eq, h])
  have hA_o (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 2 * Real.pi) :
      p θ ∈ (D j).openDisk ↔ 0 < θ ∧ θ < α := by
    have h := (mem_arc_iff_angle' ha1_m.1 ha1_m.1 ha2_m.1 ha12 h0 h1 le_rfl h2pi
      hα0.le hα1 ha1_eq ha2_eq).1
    have hsub : p θ ∈ (D j).openDisk ↔ p θ ∈ openCCWArc (D s) a₁ a₂ := by
      rw [← hAj_o]; exact ⟨fun hx => ⟨hp_mem θ, hx⟩, fun hx => hx.2⟩
    rw [hsub, h, ite_eq_left hα0]
  have hA_c (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 2 * Real.pi) :
      p θ ∈ (D j).closed ↔ θ ≤ α := by
    have h := (mem_arc_iff_angle' ha1_m.1 ha1_m.1 ha2_m.1 ha12 h0 h1 le_rfl h2pi
      hα0.le hα1 ha1_eq ha2_eq).2
    have hsub : p θ ∈ (D j).closed ↔ p θ ∈ closedCCWArc (D s) a₁ a₂ := by
      rw [← hAj_c]; exact ⟨fun hx => ⟨hp_mem θ, hx⟩, fun hx => hx.2⟩
    rw [hsub, h, ite_eq_left hα0]; exact ⟨fun hx => hx.2, fun hx => ⟨h0, hx⟩⟩
  have hB_o (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 2 * Real.pi) :
      p θ ∈ (D k).openDisk ↔ if β₁ < β₂ then β₁ < θ ∧ θ < β₂ else β₁ < θ ∨ θ < β₂ := by
    have h := (mem_arc_iff_angle' ha1_m.1 hb1_m.1 hb2_m.1 hb12 h0 h1 hβ10.le hβ11
      hβ20.le hβ21 hb1_eq hb2_eq).1
    have hsub : p θ ∈ (D k).openDisk ↔ p θ ∈ openCCWArc (D s) b₁ b₂ := by
      rw [← hAk_o]; exact ⟨fun hx => ⟨hp_mem θ, hx⟩, fun hx => hx.2⟩
    rw [hsub, h]
  have hB_c (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 2 * Real.pi) :
      p θ ∈ (D k).closed ↔ if β₁ < β₂ then β₁ ≤ θ ∧ θ ≤ β₂ else β₁ ≤ θ ∨ θ ≤ β₂ := by
    have h := (mem_arc_iff_angle' ha1_m.1 hb1_m.1 hb2_m.1 hb12 h0 h1 hβ10.le hβ11
      hβ20.le hβ21 hb1_eq hb2_eq).2
    have hsub : p θ ∈ (D k).closed ↔ p θ ∈ closedCCWArc (D s) b₁ b₂ := by
      rw [← hAk_c]; exact ⟨fun hx => ⟨hp_mem θ, hx⟩, fun hx => hx.2⟩
    rw [hsub, h]
  have hov_eq (z : ℂ) : z ∈ (D s).circle ∩ overlap3 D ↔
      z ∈ (D s).circle ∧ z ∈ (D j).closed ∧ z ∈ (D k).closed := by
    have hget (i : Fin 3) (h : z ∈ (D s).closed ∧ z ∈ (D j).closed ∧ z ∈ (D k).closed) :
        z ∈ (D i).closed := by
      by_cases hi : i = s
      · exact hi ▸ h.1
      · rcases fin3_third_eq hsj hjk hsk hi with rfl | rfl
        · exact h.2.1
        · exact h.2.2
    constructor
    · rintro ⟨hzs, hzov⟩
      have hi (i : Fin 3) : z ∈ (D i).closed := by
        fin_cases i
        · exact hzov.1.1
        · exact hzov.1.2
        · exact hzov.2
      exact ⟨hzs, hi j, hi k⟩
    · rintro ⟨hzs, hzj, hzk⟩
      have h : z ∈ (D s).closed ∧ z ∈ (D j).closed ∧ z ∈ (D k).closed :=
        ⟨sphere_subset_closedBall hzs, hzj, hzk⟩
      exact ⟨hzs, ⟨⟨hget 0 h, hget 1 h⟩, hget 2 h⟩⟩
  have hvs_mem (z : ℂ) : z ∈ (D s).circle ∩ vertexSet D ↔
      ((z = a₁ ∨ z = a₂) ∧ z ∈ (D k).openDisk) ∨
      ((z = b₁ ∨ z = b₂) ∧ z ∈ (D j).openDisk) := by
    rw [circle_inter_vertexSet_eq' hsj hjk hsk]
    simp only [pairVertices, mem_union, mem_inter_iff, hpair_j, hpair_k, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro (⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩)
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr ⟨Or.inr h1, h2⟩
      · exact Or.inr ⟨Or.inl h1, h2⟩
    · rintro (⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩)
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr ⟨Or.inr h1, h2⟩
      · exact Or.inr ⟨Or.inl h1, h2⟩
  have hcross_eq (q : ℂ) :
      (∃ t : Fin 3, t ≠ s ∧ q ∈ (D s).circle ∩ (D t).circle) ↔
        q = a₁ ∨ q = a₂ ∨ q = b₁ ∨ q = b₂ := by
    constructor
    · rintro ⟨t, hts, hq⟩
      rcases fin3_third_eq hsj hjk hsk hts with rfl | rfl
      · rw [hpair_j] at hq
        rcases hq with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · rw [hpair_k] at hq
        rcases hq with h | h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨j, hsj.symm, ha1_m⟩
      · exact ⟨j, hsj.symm, ha2_m⟩
      · exact ⟨k, hsk.symm, hb1_m⟩
      · exact ⟨k, hsk.symm, hb2_m⟩
  have hno_cross_iff {φ₁ φ₂ : ℝ} (h10 : 0 ≤ φ₁) (h11 : φ₁ < 2 * Real.pi)
      (h20 : 0 ≤ φ₂) (h21 : φ₂ < 2 * Real.pi) (hne : φ₁ ≠ φ₂) :
      (∀ t : Fin 3, t ≠ s → ∀ q ∈ (D s).circle ∩ (D t).circle,
        q ∉ openCCWArc (D s) (p φ₁) (p φ₂)) ↔
      (∀ θ, θ = 0 ∨ θ = α ∨ θ = β₁ ∨ θ = β₂ →
        ¬ (if φ₁ < φ₂ then φ₁ < θ ∧ θ < φ₂ else φ₁ < θ ∨ θ < φ₂)) := by
    have huv : p φ₁ ≠ p φ₂ := fun heq => hne (hp_inj h10 h11 h20 h21 heq)
    have hp_iff (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 2 * Real.pi) :
        p θ ∈ openCCWArc (D s) (p φ₁) (p φ₂) ↔
          if φ₁ < φ₂ then φ₁ < θ ∧ θ < φ₂ else φ₁ < θ ∨ θ < φ₂ :=
      (mem_arc_iff_angle' ha1_m.1 (hp_mem φ₁) (hp_mem φ₂) huv h0 h1 h10 h11 h20 h21 rfl rfl).1
    constructor
    · intro hno θ hθ hm
      rcases hθ with rfl | rfl | rfl | rfl
      · have h0 := (hp_iff 0 le_rfl h2pi).mpr hm
        rw [← ha1_eq] at h0; exact hno j hsj.symm a₁ ha1_m h0
      · have h0 := (hp_iff α hα0.le hα1).mpr hm
        rw [← ha2_eq] at h0; exact hno j hsj.symm a₂ ha2_m h0
      · have h0 := (hp_iff β₁ hβ10.le hβ11).mpr hm
        rw [← hb1_eq] at h0; exact hno k hsk.symm b₁ hb1_m h0
      · have h0 := (hp_iff β₂ hβ20.le hβ21).mpr hm
        rw [← hb2_eq] at h0; exact hno k hsk.symm b₂ hb2_m h0
    · intro hno t hts q hq hmem
      rcases (hcross_eq q).mp ⟨t, hts, hq⟩ with rfl | rfl | rfl | rfl
      · rw [ha1_eq] at hmem; exact hno 0 (Or.inl rfl) ((hp_iff 0 le_rfl h2pi).mp hmem)
      · rw [ha2_eq] at hmem
        exact hno α (Or.inr (Or.inl rfl)) ((hp_iff α hα0.le hα1).mp hmem)
      · rw [hb1_eq] at hmem
        exact hno β₁ (Or.inr (Or.inr (Or.inl rfl))) ((hp_iff β₁ hβ10.le hβ11).mp hmem)
      · rw [hb2_eq] at hmem
        exact hno β₂ (Or.inr (Or.inr (Or.inr rfl))) ((hp_iff β₂ hβ20.le hβ21).mp hmem)
  have mk_step {φ₁ φ₂ : ℝ} (h10 : 0 ≤ φ₁) (h11 : φ₁ < 2 * Real.pi)
      (h20 : 0 ≤ φ₂) (h21 : φ₂ < 2 * Real.pi) (hlt : φ₁ < φ₂)
      (hv1 : p φ₁ ∈ vertexSet D) (hv2 : p φ₂ ∈ vertexSet D)
      (hno : ∀ θ, θ = 0 ∨ θ = α ∨ θ = β₁ ∨ θ = β₂ → ¬ (φ₁ < θ ∧ θ < φ₂))
      (hmid_j : p ((φ₁ + φ₂) / 2) ∈ (D j).openDisk)
      (hmid_k : p ((φ₁ + φ₂) / 2) ∈ (D k).openDisk) :
      IsBoundaryArcStep D s (p φ₁) (p φ₂) := by
    have huv : p φ₁ ≠ p φ₂ := fun heq => hlt.ne (hp_inj h10 h11 h20 h21 heq)
    have hno' := (hno_cross_iff h10 h11 h20 h21 hlt.ne).mpr
      (fun θ hθ => by rw [ite_eq_left hlt]; exact hno θ hθ)
    have hmid_eq : arcMidpoint (D s) (p φ₁) (p φ₂) = p ((φ₁ + φ₂) / 2) := by
      have hΔ : arcAngle (p φ₁ - (D s).center) (p φ₂ - (D s).center) = φ₂ - φ₁ := by
        have hrel : p φ₂ - (D s).center =
            (p φ₁ - (D s).center) * Complex.exp (Complex.I * ((φ₂ - φ₁ : ℝ) : ℂ)) := by
          simp only [p, add_sub_cancel_left, mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        rw [hrel]
        exact arcAngle_mul_exp (sub_ne_zero_of_mem_circle' (hp_mem φ₁)) (by linarith) (by linarith)
      rw [arcMidpoint_eq_half_angle (hp_mem φ₁) (hp_mem φ₂) huv, hΔ]
      simp only [p, add_sub_cancel_left, mul_assoc, ← Complex.exp_add]
      congr 2; rw [← mul_add]; congr 1; push_cast; ring
    refine ⟨hv1, hv2, huv, hp_mem φ₁, hp_mem φ₂, hno', fun t hts => ?_⟩
    rw [hmid_eq]
    rcases fin3_third_eq hsj hjk hsk hts with rfl | rfl <;> assumption
  have not_step_of_gap {φ₁ φ₂ θ : ℝ} (h10 : 0 ≤ φ₁) (h11 : φ₁ < 2 * Real.pi)
      (h20 : 0 ≤ φ₂) (h21 : φ₂ < 2 * Real.pi) (hne : φ₁ ≠ φ₂)
      (hθ0 : 0 ≤ θ) (hθ1 : θ < 2 * Real.pi)
      (hin : if φ₁ < φ₂ then φ₁ < θ ∧ θ < φ₂ else φ₁ < θ ∨ θ < φ₂)
      (hout : p θ ∉ (D j).openDisk ∨ p θ ∉ (D k).openDisk) :
      ¬ IsBoundaryArcStep D s (p φ₁) (p φ₂) := by
    intro hstep
    have huv : p φ₁ ≠ p φ₂ := hstep.2.2.1
    have hmem := (mem_arc_iff_angle' ha1_m.1 (hp_mem φ₁) (hp_mem φ₂) huv
      hθ0 hθ1 h10 h11 h20 h21 rfl rfl).1.mpr hin
    rcases hout with hnj | hnk
    · exact hnj ((openCCWArc_subset_openDisk_iff_midpoint (hp_mem φ₁) (hp_mem φ₂) huv
        (hstep.2.2.2.2.2.1 j hsj.symm)).mpr (hstep.2.2.2.2.2.2 j hsj.symm) hmem)
    · exact hnk ((openCCWArc_subset_openDisk_iff_midpoint (hp_mem φ₁) (hp_mem φ₂) huv
        (hstep.2.2.2.2.2.1 k hsk.symm)).mpr (hstep.2.2.2.2.2.2 k hsk.symm) hmem)
  have not_step_of_cross {φ₁ φ₂ θ : ℝ} (h10 : 0 ≤ φ₁) (h11 : φ₁ < 2 * Real.pi)
      (h20 : 0 ≤ φ₂) (h21 : φ₂ < 2 * Real.pi) (hne : φ₁ ≠ φ₂)
      (hθ_m : θ = 0 ∨ θ = α ∨ θ = β₁ ∨ θ = β₂)
      (hin : if φ₁ < φ₂ then φ₁ < θ ∧ θ < φ₂ else φ₁ < θ ∨ θ < φ₂) :
      ¬ IsBoundaryArcStep D s (p φ₁) (p φ₂) := fun hstep =>
    (hno_cross_iff h10 h11 h20 h21 hne).mp hstep.2.2.2.2.2.1 θ hθ_m hin
  have step_endpoints_mem {u v : ℂ} (h : IsBoundaryArcStep D s u v) :
      (u = a₁ ∨ u = a₂ ∨ u = b₁ ∨ u = b₂) ∧ (v = a₁ ∨ v = a₂ ∨ v = b₁ ∨ v = b₂) := by
    have hmem (w : ℂ) (hwc : w ∈ (D s).circle) (hwv : w ∈ vertexSet D) :
        w = a₁ ∨ w = a₂ ∨ w = b₁ ∨ w = b₂ := by
      rcases (hvs_mem w).mp ⟨hwc, hwv⟩ with ⟨h1 | h1, _⟩ | ⟨h1 | h1, _⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h1))
    exact ⟨hmem u h.2.2.2.1 h.1, hmem v h.2.2.2.2.1 h.2.1⟩
  have step_no_vertex_in_open {u v : ℂ} (h : IsBoundaryArcStep D s u v)
      (w : ℂ) (hw : w ∈ vertexSet D) : w ∉ openCCWArc (D s) u v := by
    intro hmem
    have hws : w ∈ (D s).circle := by
      obtain ⟨θ, _, _, rfl⟩ := hmem; exact mem_circle_of_rot h.2.2.2.1 θ
    have hcases : w = a₁ ∨ w = a₂ ∨ w = b₁ ∨ w = b₂ := by
      rcases (hvs_mem w).mp ⟨hws, hw⟩ with ⟨h1 | h1, _⟩ | ⟨h1 | h1, _⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h1))
    obtain ⟨t, hts, ht⟩ := (hcross_eq w).mpr hcases
    exact h.2.2.2.2.2.1 t hts w ht hmem
  have hclosed_iff {φ₁ φ₂ θ : ℝ} (h10 : 0 ≤ φ₁) (h11 : φ₁ < 2 * Real.pi)
      (h20 : 0 ≤ φ₂) (h21 : φ₂ < 2 * Real.pi) (hlt : φ₁ < φ₂)
      (hθ0 : 0 ≤ θ) (hθ1 : θ < 2 * Real.pi) :
      p θ ∈ closedCCWArc (D s) (p φ₁) (p φ₂) ↔ φ₁ ≤ θ ∧ θ ≤ φ₂ := by
    have huv : p φ₁ ≠ p φ₂ := fun heq => hlt.ne (hp_inj h10 h11 h20 h21 heq)
    have h := (mem_arc_iff_angle' ha1_m.1 (hp_mem φ₁) (hp_mem φ₂) huv
      hθ0 hθ1 h10 h11 h20 h21 rfl rfl).2
    rw [h, ite_eq_left hlt]
  have openArc_disj_of_le {φ₁ φ₂ ψ₁ ψ₂ : ℝ}
      (h10 : 0 ≤ φ₁) (h11 : φ₁ < 2 * Real.pi) (h20 : 0 ≤ φ₂) (h21 : φ₂ < 2 * Real.pi)
      (h30 : 0 ≤ ψ₁) (h31 : ψ₁ < 2 * Real.pi) (h40 : 0 ≤ ψ₂) (h41 : ψ₂ < 2 * Real.pi)
      (hlt1 : φ₁ < φ₂) (hlt2 : ψ₁ < ψ₂) (hsep : φ₂ ≤ ψ₁ ∨ ψ₂ ≤ φ₁) :
      Disjoint (openCCWArc (D s) (p φ₁) (p φ₂)) (openCCWArc (D s) (p ψ₁) (p ψ₂)) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have hzc : z ∈ (D s).circle := by
      obtain ⟨θ, _, _, rfl⟩ := hz1; exact mem_circle_of_rot (hp_mem φ₁) θ
    obtain ⟨θ, hθ0, hθ1, rfl⟩ := circle_exists_angle' ha1_m.1 hzc
    have huv1 : p φ₁ ≠ p φ₂ := fun heq => hlt1.ne (hp_inj h10 h11 h20 h21 heq)
    have huv2 : p ψ₁ ≠ p ψ₂ := fun heq => hlt2.ne (hp_inj h30 h31 h40 h41 heq)
    have hm1 := (mem_arc_iff_angle' ha1_m.1 (hp_mem φ₁) (hp_mem φ₂) huv1
      hθ0 hθ1 h10 h11 h20 h21 rfl rfl).1.mp hz1
    have hm2 := (mem_arc_iff_angle' ha1_m.1 (hp_mem ψ₁) (hp_mem ψ₂) huv2
      hθ0 hθ1 h30 h31 h40 h41 rfl rfl).1.mp hz2
    rw [ite_eq_left hlt1] at hm1
    rw [ite_eq_left hlt2] at hm2
    rcases hsep with h | h <;> linarith
  have ha1_v_iff : a₁ ∈ vertexSet D ↔ β₂ < β₁ := by
    have hsub : a₁ ∈ vertexSet D ↔ a₁ ∈ (D s).circle ∩ vertexSet D :=
      ⟨fun h => ⟨ha1_m.1, h⟩, fun h => h.2⟩
    rw [hsub, hvs_mem]
    simp only [true_or, true_and, ha1b1, ha1b2, or_self, false_and, or_false]
    rw [ha1_eq, hB_o 0 le_rfl h2pi]
    by_cases h : β₁ < β₂
    · rw [ite_eq_left h]; exact ⟨fun ⟨hx, _⟩ => by linarith, fun hx => by linarith⟩
    · rw [ite_eq_right h]
      exact ⟨fun _ => lt_of_le_of_ne (not_lt.mp h) hβ₁β₂.symm, fun _ => Or.inr hβ20⟩
  have ha2_v_iff : a₂ ∈ vertexSet D ↔ if β₁ < β₂ then β₁ < α ∧ α < β₂ else β₁ < α ∨ α < β₂ := by
    have hsub : a₂ ∈ vertexSet D ↔ a₂ ∈ (D s).circle ∩ vertexSet D :=
      ⟨fun h => ⟨ha2_m.1, h⟩, fun h => h.2⟩
    rw [hsub, hvs_mem]
    simp only [or_true, true_and, ha2b1, ha2b2, or_self, false_and, or_false]
    rw [ha2_eq, hB_o α hα0.le hα1]
  have hb1_v_iff : b₁ ∈ vertexSet D ↔ β₁ < α := by
    have hsub : b₁ ∈ vertexSet D ↔ b₁ ∈ (D s).circle ∩ vertexSet D :=
      ⟨fun h => ⟨hb1_m.1, h⟩, fun h => h.2⟩
    rw [hsub, hvs_mem]
    simp only [ha1b1.symm, ha2b1.symm, or_self, false_and, false_or, true_or, true_and]
    rw [hb1_eq, hA_o β₁ hβ10.le hβ11]; exact ⟨fun h => h.2, fun h => ⟨hβ10, h⟩⟩
  have hb2_v_iff : b₂ ∈ vertexSet D ↔ β₂ < α := by
    have hsub : b₂ ∈ vertexSet D ↔ b₂ ∈ (D s).circle ∩ vertexSet D :=
      ⟨fun h => ⟨hb2_m.1, h⟩, fun h => h.2⟩
    rw [hsub, hvs_mem]
    simp only [ha1b2.symm, ha2b2.symm, or_self, false_and, false_or, or_true, true_and]
    rw [hb2_eq, hA_o β₂ hβ20.le hβ21]; exact ⟨fun h => h.2, fun h => ⟨hβ20, h⟩⟩
  have h1 := lt_or_gt_of_ne hαβ₁
  have h2 := lt_or_gt_of_ne hαβ₂
  have h3 := lt_or_gt_of_ne hβ₁β₂
  -- Case split on the 6 linear orderings of α, β₁, β₂
  rcases h1 with hα1' | h1α <;> rcases h2 with hα2' | h2α <;> rcases h3 with h12' | h21'
  · -- Case 1: α < β₁ < β₂ (empty)
    have hna1 : a₁ ∉ vertexSet D := by rw [ha1_v_iff]; linarith
    have hna2 : a₂ ∉ vertexSet D := by rw [ha2_v_iff, ite_eq_left h12']; rintro ⟨hx, _⟩; linarith
    have hnb1 : b₁ ∉ vertexSet D := by rw [hb1_v_iff]; linarith
    have hnb2 : b₂ ∉ vertexSet D := by rw [hb2_v_iff]; linarith
    have hnone : ∀ u v : ℂ, ¬ IsBoundaryArcStep D s u v := fun u v h => by
      rcases (step_endpoints_mem h).1 with rfl | rfl | rfl | rfl
      · exact hna1 h.1
      · exact hna2 h.1
      · exact hnb1 h.1
      · exact hnb2 h.1
    have hcard0 : ((D s).circle ∩ vertexSet D).ncard = 0 :=
      circle_card_zero_of_empty fun z hz => by
        rcases (hvs_mem z).mp hz with ⟨rfl | rfl, _⟩ | ⟨rfl | rfl, _⟩
        · exact hna1 hz.2
        · exact hna2 hz.2
        · exact hnb1 hz.2
        · exact hnb2 hz.2
    refine ⟨fun _ _ h => (hnone _ _ h).elim,
      fun u hu hor => by rcases hor with rfl | rfl <;> [exact (hna1 hu).elim; exact (hnb1 hu).elim],
      fun _ _ _ h => hnone _ _ h, ?_,
      fun _ _ _ _ h => (hnone _ _ h).elim,
      fun _ _ h => (hnone _ _ h).elim,
      fun hc => by omega, fun hc => by omega⟩
    ext z
    simp only [mem_iUnion, mem_ofPred_eq, hnone, IsEmpty.exists_iff, exists_const, iff_false]
    intro hz
    rw [hov_eq] at hz
    obtain ⟨θ, hθ0, hθ1, hz_eq⟩ := circle_exists_angle' ha1_m.1 hz.1
    have hleA := (hA_c θ hθ0 hθ1).mp (by rw [show p θ = z from hz_eq.symm]; exact hz.2.1)
    have hleB := (hB_c θ hθ0 hθ1).mp (by rw [show p θ = z from hz_eq.symm]; exact hz.2.2)
    rw [ite_eq_left h12'] at hleB; linarith
  · -- Case 2: α < β₂ < β₁ (single step a₁ → a₂)
    have ha1v : a₁ ∈ vertexSet D := by rw [ha1_v_iff]; linarith
    have ha2v : a₂ ∈ vertexSet D := by
      rw [ha2_v_iff, ite_eq_right (not_lt.mpr h21'.le)]; exact Or.inr hα2'
    have hnb1 : b₁ ∉ vertexSet D := by rw [hb1_v_iff]; linarith
    have hnb2 : b₂ ∉ vertexSet D := by rw [hb2_v_iff]; linarith
    have hs1 : IsBoundaryArcStep D s a₁ a₂ := by
      rw [ha1_eq, ha2_eq]
      refine mk_step le_rfl h2pi hα0.le hα1 hα0 (ha1_eq ▸ ha1v) (ha2_eq ▸ ha2v) ?_ ?_ ?_
      · rintro θ (rfl | rfl | rfl | rfl) ⟨h, h'⟩ <;> linarith
      · exact (hA_o _ (by linarith) (by linarith)).mpr ⟨by linarith, by linarith⟩
      · rw [hB_o _ (by linarith) (by linarith), ite_eq_right (not_lt.mpr h21'.le)]
        exact Or.inr (by linarith)
    have hn_rev : ¬ IsBoundaryArcStep D s a₂ a₁ := by
      rw [ha1_eq, ha2_eq]
      exact not_step_of_cross hα0.le hα1 le_rfl h2pi hα0.ne' (Or.inr (Or.inr (Or.inl rfl)))
        (by rw [ite_eq_right (not_lt.mpr hα0.le)]; exact Or.inl hα1')
    have hiff (u v : ℂ) : IsBoundaryArcStep D s u v ↔ u = a₁ ∧ v = a₂ := by
      constructor
      · intro h
        have ⟨hu, hv⟩ := step_endpoints_mem h
        rcases hu with rfl | rfl | rfl | rfl
        · rcases hv with rfl | rfl | rfl | rfl
          · exact (h.2.2.1 rfl).elim
          · exact ⟨rfl, rfl⟩
          · exact (hnb1 h.2.1).elim
          · exact (hnb2 h.2.1).elim
        · rcases hv with rfl | rfl | rfl | rfl
          · exact (hn_rev h).elim
          · exact (h.2.2.1 rfl).elim
          · exact (hnb1 h.2.1).elim
          · exact (hnb2 h.2.1).elim
        · exact (hnb1 h.1).elim
        · exact (hnb2 h.1).elim
      · rintro ⟨rfl, rfl⟩; exact hs1
    have hvs_eq : (D s).circle ∩ vertexSet D = {a₁, a₂} := by
      ext z; simp only [mem_insert_iff, mem_singleton_iff]
      constructor
      · intro hz; rcases (hvs_mem z).mp hz with ⟨h | h, _⟩ | ⟨rfl | rfl, _⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact (hnb1 hz.2).elim
        · exact (hnb2 hz.2).elim
      · rintro (rfl | rfl)
        · exact ⟨ha1_m.1, ha1v⟩
        · exact ⟨ha2_m.1, ha2v⟩
    have hcard2 : ((D s).circle ∩ vertexSet D).ncard = 2 := by
      rw [hvs_eq, Set.ncard_pair ha12]
    refine ⟨fun u v h => by obtain ⟨rfl, rfl⟩ := (hiff u v).mp h; exact ⟨Or.inl rfl, Or.inl rfl⟩,
      fun u hu hor => by
        rcases hor with rfl | rfl
        · exact ⟨a₂, hs1, fun v hv => ((hiff a₁ v).mp hv).2⟩
        · exact (hnb1 hu).elim,
      fun u hor v hv => by
        obtain ⟨rfl, _⟩ := (hiff u v).mp hv
        rcases hor with h | h
        · exact ha12 h
        · exact ha1b2 h, ?_,
      fun u₁ v₁ u₂ v₂ h1 h2 hne => by
        obtain ⟨rfl, _⟩ := (hiff u₁ v₁).mp h1; obtain ⟨rfl, _⟩ := (hiff u₂ v₂).mp h2
        exact (hne rfl).elim,
      fun u v h => step_no_vertex_in_open h,
      fun _ => ⟨a₁, a₂, ha12, hvs_eq, hs1, hn_rev⟩,
      fun hc => by omega⟩
    ext z
    rw [hov_eq]
    have hrhs : z ∈ (⋃ q ∈ {q : ℂ × ℂ | IsBoundaryArcStep D s q.1 q.2},
        closedCCWArc (D s) q.1 q.2) ↔ z ∈ closedCCWArc (D s) a₁ a₂ := by
      simp only [mem_iUnion, mem_ofPred_eq, Prod.exists, hiff]
      exact ⟨fun ⟨_, _, ⟨rfl, rfl⟩, hz⟩ => hz, fun hz => ⟨a₁, a₂, ⟨rfl, rfl⟩, hz⟩⟩
    rw [hrhs]
    constructor
    · rintro ⟨hzs, hzj, _⟩
      obtain ⟨θ, hθ0, hθ1, hz_eq⟩ := circle_exists_angle' ha1_m.1 hzs
      rw [show z = p θ from hz_eq] at hzj ⊢
      have hleA := (hA_c θ hθ0 hθ1).mp hzj
      rw [show closedCCWArc (D s) a₁ a₂ = closedCCWArc (D s) (p 0) (p α) by rw [ha1_eq, ha2_eq]]
      exact (hclosed_iff le_rfl h2pi hα0.le hα1 hα0 hθ0 hθ1).mpr ⟨hθ0, hleA⟩
    · intro hz
      have hzc : z ∈ (D s).circle := by
        obtain ⟨θ, _, _, rfl⟩ := hz; exact mem_circle_of_rot ha1_m.1 θ
      obtain ⟨θ, hθ0, hθ1, hz_eq⟩ := circle_exists_angle' ha1_m.1 hzc
      rw [show z = p θ from hz_eq] at hz ⊢
      rw [show closedCCWArc (D s) a₁ a₂ = closedCCWArc (D s) (p 0) (p α) by
        rw [ha1_eq, ha2_eq]] at hz
      have ⟨_, hθa⟩ := (hclosed_iff le_rfl h2pi hα0.le hα1 hα0 hθ0 hθ1).mp hz
      refine ⟨hp_mem θ, (hA_c θ hθ0 hθ1).mpr hθa, ?_⟩
      rw [hB_c θ hθ0 hθ1, ite_eq_right (not_lt.mpr h21'.le)]; exact Or.inr (by linarith)
  · linarith
  · -- Case 3: β₂ < α < β₁ (single step a₁ → b₂)
    have ha1v : a₁ ∈ vertexSet D := by rw [ha1_v_iff]; linarith
    have hb2v : b₂ ∈ vertexSet D := by rw [hb2_v_iff]; linarith
    have hna2 : a₂ ∉ vertexSet D := by
      rw [ha2_v_iff, ite_eq_right (not_lt.mpr h21'.le)]; rintro (h | h) <;> linarith
    have hnb1 : b₁ ∉ vertexSet D := by rw [hb1_v_iff]; linarith
    have hs1 : IsBoundaryArcStep D s a₁ b₂ := by
      rw [ha1_eq, hb2_eq]
      refine mk_step le_rfl h2pi hβ20.le hβ21 hβ20 (ha1_eq ▸ ha1v) (hb2_eq ▸ hb2v) ?_ ?_ ?_
      · rintro θ (rfl | rfl | rfl | rfl) ⟨h, h'⟩ <;> linarith
      · exact (hA_o _ (by linarith) (by linarith)).mpr ⟨by linarith, by linarith⟩
      · rw [hB_o _ (by linarith) (by linarith), ite_eq_right (not_lt.mpr h21'.le)]
        exact Or.inr (by linarith)
    have hn_rev : ¬ IsBoundaryArcStep D s b₂ a₁ := by
      rw [ha1_eq, hb2_eq]
      exact not_step_of_cross hβ20.le hβ21 le_rfl h2pi hβ20.ne' (Or.inr (Or.inl rfl))
        (by rw [ite_eq_right (not_lt.mpr hβ20.le)]; exact Or.inl h2α)
    have hiff (u v : ℂ) : IsBoundaryArcStep D s u v ↔ u = a₁ ∧ v = b₂ := by
      constructor
      · intro h
        have ⟨hu, hv⟩ := step_endpoints_mem h
        rcases hu with rfl | rfl | rfl | rfl
        · rcases hv with rfl | rfl | rfl | rfl
          · exact (h.2.2.1 rfl).elim
          · exact (hna2 h.2.1).elim
          · exact (hnb1 h.2.1).elim
          · exact ⟨rfl, rfl⟩
        · exact (hna2 h.1).elim
        · exact (hnb1 h.1).elim
        · rcases hv with rfl | rfl | rfl | rfl
          · exact (hn_rev h).elim
          · exact (hna2 h.2.1).elim
          · exact (hnb1 h.2.1).elim
          · exact (h.2.2.1 rfl).elim
      · rintro ⟨rfl, rfl⟩; exact hs1
    have hvs_eq : (D s).circle ∩ vertexSet D = {a₁, b₂} := by
      ext z; simp only [mem_insert_iff, mem_singleton_iff]
      constructor
      · intro hz; rcases (hvs_mem z).mp hz with ⟨rfl | rfl, _⟩ | ⟨rfl | rfl, _⟩
        · exact Or.inl rfl
        · exact (hna2 hz.2).elim
        · exact (hnb1 hz.2).elim
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨ha1_m.1, ha1v⟩
        · exact ⟨hb2_m.1, hb2v⟩
    have hcard2 : ((D s).circle ∩ vertexSet D).ncard = 2 := by
      rw [hvs_eq, Set.ncard_pair ha1b2]
    refine ⟨fun u v h => by obtain ⟨rfl, rfl⟩ := (hiff u v).mp h; exact ⟨Or.inl rfl, Or.inr rfl⟩,
      fun u hu hor => by
        rcases hor with rfl | rfl
        · exact ⟨b₂, hs1, fun v hv => ((hiff a₁ v).mp hv).2⟩
        · exact (hnb1 hu).elim,
      fun u hor v hv => by
        obtain ⟨rfl, _⟩ := (hiff u v).mp hv
        rcases hor with h | h
        · exact ha12 h
        · exact ha1b2 h, ?_,
      fun u₁ v₁ u₂ v₂ h1 h2 hne => by
        obtain ⟨rfl, _⟩ := (hiff u₁ v₁).mp h1; obtain ⟨rfl, _⟩ := (hiff u₂ v₂).mp h2
        exact (hne rfl).elim,
      fun u v h => step_no_vertex_in_open h,
      fun _ => ⟨a₁, b₂, ha1b2, hvs_eq, hs1, hn_rev⟩,
      fun hc => by omega⟩
    ext z
    rw [hov_eq]
    have hrhs : z ∈ (⋃ q ∈ {q : ℂ × ℂ | IsBoundaryArcStep D s q.1 q.2},
        closedCCWArc (D s) q.1 q.2) ↔ z ∈ closedCCWArc (D s) a₁ b₂ := by
      simp only [mem_iUnion, mem_ofPred_eq, Prod.exists, hiff]
      exact ⟨fun ⟨_, _, ⟨rfl, rfl⟩, hz⟩ => hz, fun hz => ⟨a₁, b₂, ⟨rfl, rfl⟩, hz⟩⟩
    rw [hrhs]
    constructor
    · rintro ⟨hzs, hzj, hzk⟩
      obtain ⟨θ, hθ0, hθ1, hz_eq⟩ := circle_exists_angle' ha1_m.1 hzs
      rw [show z = p θ from hz_eq] at hzj hzk ⊢
      have hleA := (hA_c θ hθ0 hθ1).mp hzj
      have hleB := (hB_c θ hθ0 hθ1).mp hzk
      rw [ite_eq_right (not_lt.mpr h21'.le)] at hleB
      have hθb : θ ≤ β₂ := by rcases hleB with h | h <;> linarith
      rw [show closedCCWArc (D s) a₁ b₂ = closedCCWArc (D s) (p 0) (p β₂) by rw [ha1_eq, hb2_eq]]
      exact (hclosed_iff le_rfl h2pi hβ20.le hβ21 hβ20 hθ0 hθ1).mpr ⟨hθ0, hθb⟩
    · intro hz
      have hzc : z ∈ (D s).circle := by
        obtain ⟨θ, _, _, rfl⟩ := hz; exact mem_circle_of_rot ha1_m.1 θ
      obtain ⟨θ, hθ0, hθ1, hz_eq⟩ := circle_exists_angle' ha1_m.1 hzc
      rw [show z = p θ from hz_eq] at hz ⊢
      rw [show closedCCWArc (D s) a₁ b₂ = closedCCWArc (D s) (p 0) (p β₂) by
        rw [ha1_eq, hb2_eq]] at hz
      have ⟨_, hθb⟩ := (hclosed_iff le_rfl h2pi hβ20.le hβ21 hβ20 hθ0 hθ1).mp hz
      refine ⟨hp_mem θ, (hA_c θ hθ0 hθ1).mpr (by linarith), ?_⟩
      rw [hB_c θ hθ0 hθ1, ite_eq_right (not_lt.mpr h21'.le)]; exact Or.inr hθb
  · -- Case 4: β₁ < α < β₂ (single step b₁ → a₂)
    have hb1v : b₁ ∈ vertexSet D := by rw [hb1_v_iff]; linarith
    have ha2v : a₂ ∈ vertexSet D := by rw [ha2_v_iff, ite_eq_left h12']; exact ⟨h1α, hα2'⟩
    have hna1 : a₁ ∉ vertexSet D := by rw [ha1_v_iff]; linarith
    have hnb2 : b₂ ∉ vertexSet D := by rw [hb2_v_iff]; linarith
    have hs1 : IsBoundaryArcStep D s b₁ a₂ := by
      rw [hb1_eq, ha2_eq]
      refine mk_step hβ10.le hβ11 hα0.le hα1 h1α (hb1_eq ▸ hb1v) (ha2_eq ▸ ha2v) ?_ ?_ ?_
      · rintro θ (rfl | rfl | rfl | rfl) ⟨h, h'⟩ <;> linarith
      · exact (hA_o _ (by linarith) (by linarith)).mpr ⟨by linarith, by linarith⟩
      · rw [hB_o _ (by linarith) (by linarith), ite_eq_left h12']
        exact ⟨by linarith, by linarith⟩
    have hn_rev : ¬ IsBoundaryArcStep D s a₂ b₁ := by
      rw [hb1_eq, ha2_eq]
      exact not_step_of_cross hα0.le hα1 hβ10.le hβ11 h1α.ne' (Or.inr (Or.inr (Or.inr rfl)))
        (by rw [ite_eq_right (not_lt.mpr h1α.le)]; exact Or.inl hα2')
    have hiff (u v : ℂ) : IsBoundaryArcStep D s u v ↔ u = b₁ ∧ v = a₂ := by
      constructor
      · intro h
        have ⟨hu, hv⟩ := step_endpoints_mem h
        rcases hu with rfl | rfl | rfl | rfl
        · exact (hna1 h.1).elim
        · rcases hv with rfl | rfl | rfl | rfl
          · exact (hna1 h.2.1).elim
          · exact (h.2.2.1 rfl).elim
          · exact (hn_rev h).elim
          · exact (hnb2 h.2.1).elim
        · rcases hv with rfl | rfl | rfl | rfl
          · exact (hna1 h.2.1).elim
          · exact ⟨rfl, rfl⟩
          · exact (h.2.2.1 rfl).elim
          · exact (hnb2 h.2.1).elim
        · exact (hnb2 h.1).elim
      · rintro ⟨rfl, rfl⟩; exact hs1
    have hvs_eq : (D s).circle ∩ vertexSet D = {b₁, a₂} := by
      ext z; simp only [mem_insert_iff, mem_singleton_iff]
      constructor
      · intro hz; rcases (hvs_mem z).mp hz with ⟨rfl | rfl, _⟩ | ⟨rfl | rfl, _⟩
        · exact (hna1 hz.2).elim
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact (hnb2 hz.2).elim
      · rintro (rfl | rfl)
        · exact ⟨hb1_m.1, hb1v⟩
        · exact ⟨ha2_m.1, ha2v⟩
    have hcard2 : ((D s).circle ∩ vertexSet D).ncard = 2 := by
      rw [hvs_eq, Set.ncard_pair ha2b1.symm]
    refine ⟨fun u v h => by obtain ⟨rfl, rfl⟩ := (hiff u v).mp h; exact ⟨Or.inr rfl, Or.inl rfl⟩,
      fun u hu hor => by
        rcases hor with rfl | rfl
        · exact (hna1 hu).elim
        · exact ⟨a₂, hs1, fun v hv => ((hiff b₁ v).mp hv).2⟩,
      fun u hor v hv => by
        obtain ⟨rfl, _⟩ := (hiff u v).mp hv
        rcases hor with h | h
        · exact ha2b1.symm h
        · exact hb12 h, ?_,
      fun u₁ v₁ u₂ v₂ h1 h2 hne => by
        obtain ⟨rfl, _⟩ := (hiff u₁ v₁).mp h1; obtain ⟨rfl, _⟩ := (hiff u₂ v₂).mp h2
        exact (hne rfl).elim,
      fun u v h => step_no_vertex_in_open h,
      fun _ => ⟨b₁, a₂, ha2b1.symm, hvs_eq, hs1, hn_rev⟩,
      fun hc => by omega⟩
    ext z
    rw [hov_eq]
    have hrhs : z ∈ (⋃ q ∈ {q : ℂ × ℂ | IsBoundaryArcStep D s q.1 q.2},
        closedCCWArc (D s) q.1 q.2) ↔ z ∈ closedCCWArc (D s) b₁ a₂ := by
      simp only [mem_iUnion, mem_ofPred_eq, Prod.exists, hiff]
      exact ⟨fun ⟨_, _, ⟨rfl, rfl⟩, hz⟩ => hz, fun hz => ⟨b₁, a₂, ⟨rfl, rfl⟩, hz⟩⟩
    rw [hrhs]
    constructor
    · rintro ⟨hzs, hzj, hzk⟩
      obtain ⟨θ, hθ0, hθ1, hz_eq⟩ := circle_exists_angle' ha1_m.1 hzs
      rw [show z = p θ from hz_eq] at hzj hzk ⊢
      have hleA := (hA_c θ hθ0 hθ1).mp hzj
      have hleB := (hB_c θ hθ0 hθ1).mp hzk
      rw [ite_eq_left h12'] at hleB
      rw [show closedCCWArc (D s) b₁ a₂ = closedCCWArc (D s) (p β₁) (p α) by rw [hb1_eq, ha2_eq]]
      exact (hclosed_iff hβ10.le hβ11 hα0.le hα1 h1α hθ0 hθ1).mpr ⟨hleB.1, hleA⟩
    · intro hz
      have hzc : z ∈ (D s).circle := by
        obtain ⟨θ, _, _, rfl⟩ := hz; exact mem_circle_of_rot hb1_m.1 θ
      obtain ⟨θ, hθ0, hθ1, hz_eq⟩ := circle_exists_angle' ha1_m.1 hzc
      rw [show z = p θ from hz_eq] at hz ⊢
      rw [show closedCCWArc (D s) b₁ a₂ = closedCCWArc (D s) (p β₁) (p α) by
        rw [hb1_eq, ha2_eq]] at hz
      have ⟨hθ1', hθ2'⟩ := (hclosed_iff hβ10.le hβ11 hα0.le hα1 h1α hθ0 hθ1).mp hz
      refine ⟨hp_mem θ, (hA_c θ hθ0 hθ1).mpr hθ2', ?_⟩
      rw [hB_c θ hθ0 hθ1, ite_eq_left h12']; exact ⟨hθ1', by linarith⟩
  · linarith
  · -- Case 5: β₁ < β₂ < α (single step b₁ → b₂)
    have hb1v : b₁ ∈ vertexSet D := by rw [hb1_v_iff]; linarith
    have hb2v : b₂ ∈ vertexSet D := by rw [hb2_v_iff]; linarith
    have hna1 : a₁ ∉ vertexSet D := by rw [ha1_v_iff]; linarith
    have hna2 : a₂ ∉ vertexSet D := by rw [ha2_v_iff, ite_eq_left h12']; rintro ⟨_, h⟩; linarith
    have hs1 : IsBoundaryArcStep D s b₁ b₂ := by
      rw [hb1_eq, hb2_eq]
      refine mk_step hβ10.le hβ11 hβ20.le hβ21 h12' (hb1_eq ▸ hb1v) (hb2_eq ▸ hb2v) ?_ ?_ ?_
      · rintro θ (rfl | rfl | rfl | rfl) ⟨h, h'⟩ <;> linarith
      · exact (hA_o _ (by linarith) (by linarith)).mpr ⟨by linarith, by linarith⟩
      · rw [hB_o _ (by linarith) (by linarith), ite_eq_left h12']
        exact ⟨by linarith, by linarith⟩
    have hn_rev : ¬ IsBoundaryArcStep D s b₂ b₁ := by
      rw [hb1_eq, hb2_eq]
      exact not_step_of_cross hβ20.le hβ21 hβ10.le hβ11 h12'.ne' (Or.inr (Or.inl rfl))
        (by rw [ite_eq_right (not_lt.mpr h12'.le)]; exact Or.inl h2α)
    have hiff (u v : ℂ) : IsBoundaryArcStep D s u v ↔ u = b₁ ∧ v = b₂ := by
      constructor
      · intro h
        have ⟨hu, hv⟩ := step_endpoints_mem h
        rcases hu with rfl | rfl | rfl | rfl
        · exact (hna1 h.1).elim
        · exact (hna2 h.1).elim
        · rcases hv with rfl | rfl | rfl | rfl
          · exact (hna1 h.2.1).elim
          · exact (hna2 h.2.1).elim
          · exact (h.2.2.1 rfl).elim
          · exact ⟨rfl, rfl⟩
        · rcases hv with rfl | rfl | rfl | rfl
          · exact (hna1 h.2.1).elim
          · exact (hna2 h.2.1).elim
          · exact (hn_rev h).elim
          · exact (h.2.2.1 rfl).elim
      · rintro ⟨rfl, rfl⟩; exact hs1
    have hvs_eq : (D s).circle ∩ vertexSet D = {b₁, b₂} := by
      ext z; simp only [mem_insert_iff, mem_singleton_iff]
      constructor
      · intro hz; rcases (hvs_mem z).mp hz with ⟨rfl | rfl, _⟩ | ⟨rfl | rfl, _⟩
        · exact (hna1 hz.2).elim
        · exact (hna2 hz.2).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hb1_m.1, hb1v⟩
        · exact ⟨hb2_m.1, hb2v⟩
    have hcard2 : ((D s).circle ∩ vertexSet D).ncard = 2 := by
      rw [hvs_eq, Set.ncard_pair hb12]
    refine ⟨fun u v h => by obtain ⟨rfl, rfl⟩ := (hiff u v).mp h; exact ⟨Or.inr rfl, Or.inr rfl⟩,
      fun u hu hor => by
        rcases hor with rfl | rfl
        · exact (hna1 hu).elim
        · exact ⟨b₂, hs1, fun v hv => ((hiff b₁ v).mp hv).2⟩,
      fun u hor v hv => by
        obtain ⟨rfl, _⟩ := (hiff u v).mp hv
        rcases hor with h | h
        · exact ha2b1.symm h
        · exact hb12 h, ?_,
      fun u₁ v₁ u₂ v₂ h1 h2 hne => by
        obtain ⟨rfl, _⟩ := (hiff u₁ v₁).mp h1; obtain ⟨rfl, _⟩ := (hiff u₂ v₂).mp h2
        exact (hne rfl).elim,
      fun u v h => step_no_vertex_in_open h,
      fun _ => ⟨b₁, b₂, hb12, hvs_eq, hs1, hn_rev⟩,
      fun hc => by omega⟩
    ext z
    rw [hov_eq]
    have hrhs : z ∈ (⋃ q ∈ {q : ℂ × ℂ | IsBoundaryArcStep D s q.1 q.2},
        closedCCWArc (D s) q.1 q.2) ↔ z ∈ closedCCWArc (D s) b₁ b₂ := by
      simp only [mem_iUnion, mem_ofPred_eq, Prod.exists, hiff]
      exact ⟨fun ⟨_, _, ⟨rfl, rfl⟩, hz⟩ => hz, fun hz => ⟨b₁, b₂, ⟨rfl, rfl⟩, hz⟩⟩
    rw [hrhs]
    constructor
    · rintro ⟨hzs, _, hzk⟩
      obtain ⟨θ, hθ0, hθ1, hz_eq⟩ := circle_exists_angle' ha1_m.1 hzs
      rw [show z = p θ from hz_eq] at hzk ⊢
      have hleB := (hB_c θ hθ0 hθ1).mp hzk
      rw [ite_eq_left h12'] at hleB
      rw [show closedCCWArc (D s) b₁ b₂ = closedCCWArc (D s) (p β₁) (p β₂) by rw [hb1_eq, hb2_eq]]
      exact (hclosed_iff hβ10.le hβ11 hβ20.le hβ21 h12' hθ0 hθ1).mpr hleB
    · intro hz
      have hzc : z ∈ (D s).circle := by
        obtain ⟨θ, _, _, rfl⟩ := hz; exact mem_circle_of_rot hb1_m.1 θ
      obtain ⟨θ, hθ0, hθ1, hz_eq⟩ := circle_exists_angle' ha1_m.1 hzc
      rw [show z = p θ from hz_eq] at hz ⊢
      rw [show closedCCWArc (D s) b₁ b₂ = closedCCWArc (D s) (p β₁) (p β₂) by
        rw [hb1_eq, hb2_eq]] at hz
      have ⟨hθ1', hθ2'⟩ := (hclosed_iff hβ10.le hβ11 hβ20.le hβ21 h12' hθ0 hθ1).mp hz
      refine ⟨hp_mem θ, (hA_c θ hθ0 hθ1).mpr (by linarith), ?_⟩
      rw [hB_c θ hθ0 hθ1, ite_eq_left h12']; exact ⟨hθ1', hθ2'⟩
  · -- Case 6: β₂ < β₁ < α (two steps: a₁ → b₂ and b₁ → a₂)
    have ha1v : a₁ ∈ vertexSet D := by rw [ha1_v_iff]; linarith
    have ha2v : a₂ ∈ vertexSet D := by
      rw [ha2_v_iff, ite_eq_right (not_lt.mpr h21'.le)]; exact Or.inl h1α
    have hb1v : b₁ ∈ vertexSet D := by rw [hb1_v_iff]; linarith
    have hb2v : b₂ ∈ vertexSet D := by rw [hb2_v_iff]; linarith
    have hs1 : IsBoundaryArcStep D s a₁ b₂ := by
      rw [ha1_eq, hb2_eq]
      refine mk_step le_rfl h2pi hβ20.le hβ21 hβ20 (ha1_eq ▸ ha1v) (hb2_eq ▸ hb2v) ?_ ?_ ?_
      · rintro θ (rfl | rfl | rfl | rfl) ⟨h, h'⟩ <;> linarith
      · exact (hA_o _ (by linarith) (by linarith)).mpr ⟨by linarith, by linarith⟩
      · rw [hB_o _ (by linarith) (by linarith), ite_eq_right (not_lt.mpr h21'.le)]
        exact Or.inr (by linarith)
    have hs2 : IsBoundaryArcStep D s b₁ a₂ := by
      rw [hb1_eq, ha2_eq]
      refine mk_step hβ10.le hβ11 hα0.le hα1 h1α (hb1_eq ▸ hb1v) (ha2_eq ▸ ha2v) ?_ ?_ ?_
      · rintro θ (rfl | rfl | rfl | rfl) ⟨h, h'⟩ <;> linarith
      · exact (hA_o _ (by linarith) (by linarith)).mpr ⟨by linarith, by linarith⟩
      · rw [hB_o _ (by linarith) (by linarith), ite_eq_right (not_lt.mpr h21'.le)]
        exact Or.inl (by linarith)
    have hiff (u v : ℂ) : IsBoundaryArcStep D s u v ↔ (u = a₁ ∧ v = b₂) ∨ (u = b₁ ∧ v = a₂) := by
      constructor
      · intro h
        have ⟨hu, hv⟩ := step_endpoints_mem h
        rcases hu with rfl | rfl | rfl | rfl
        · rcases hv with rfl | rfl | rfl | rfl
          · exact (h.2.2.1 rfl).elim
          · rw [ha1_eq, ha2_eq] at h
            exact (not_step_of_cross le_rfl h2pi hα0.le hα1 hα0.ne
              (Or.inr (Or.inr (Or.inr rfl)))
              (by rw [ite_eq_left hα0]; exact ⟨hβ20, by linarith⟩) h).elim
          · rw [ha1_eq, hb1_eq] at h
            exact (not_step_of_cross le_rfl h2pi hβ10.le hβ11 hβ10.ne
              (Or.inr (Or.inr (Or.inr rfl)))
              (by rw [ite_eq_left hβ10]; exact ⟨hβ20, h21'⟩) h).elim
          · exact Or.inl ⟨rfl, rfl⟩
        · rcases hv with rfl | rfl | rfl | rfl
          · rw [ha2_eq, ha1_eq] at h
            exact (not_step_of_gap hα0.le hα1 le_rfl h2pi hα0.ne'
              (θ := (α + 2 * Real.pi) / 2) (by linarith) (by linarith)
              (by rw [ite_eq_right (not_lt.mpr hα0.le)]; exact Or.inl (by linarith))
              (Or.inl (by rw [hA_o _ (by linarith) (by linarith)]; rintro ⟨_, hx⟩; linarith))
              h).elim
          · exact (h.2.2.1 rfl).elim
          · rw [ha2_eq, hb1_eq] at h
            exact (not_step_of_cross hα0.le hα1 hβ10.le hβ11 h1α.ne'
              (Or.inr (Or.inr (Or.inr rfl)))
              (by rw [ite_eq_right (not_lt.mpr h1α.le)]; exact Or.inr h21') h).elim
          · rw [ha2_eq, hb2_eq] at h
            exact (not_step_of_cross hα0.le hα1 hβ20.le hβ21 (by linarith) (Or.inl rfl)
              (by rw [ite_eq_right (not_lt.mpr (by linarith))]; exact Or.inr hβ20) h).elim
        · rcases hv with rfl | rfl | rfl | rfl
          · rw [hb1_eq, ha1_eq] at h
            exact (not_step_of_cross hβ10.le hβ11 le_rfl h2pi hβ10.ne'
              (Or.inr (Or.inl rfl))
              (by rw [ite_eq_right (not_lt.mpr hβ10.le)]; exact Or.inl h1α) h).elim
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (h.2.2.1 rfl).elim
          · rw [hb1_eq, hb2_eq] at h
            exact (not_step_of_cross hβ10.le hβ11 hβ20.le hβ21 h21'.ne'
              (Or.inr (Or.inl rfl))
              (by rw [ite_eq_right (not_lt.mpr h21'.le)]; exact Or.inl h1α) h).elim
        · rcases hv with rfl | rfl | rfl | rfl
          · rw [hb2_eq, ha1_eq] at h
            exact (not_step_of_cross hβ20.le hβ21 le_rfl h2pi hβ20.ne'
              (Or.inr (Or.inr (Or.inl rfl)))
              (by rw [ite_eq_right (not_lt.mpr hβ20.le)]; exact Or.inl h21') h).elim
          · rw [hb2_eq, ha2_eq] at h
            exact (not_step_of_cross hβ20.le hβ21 hα0.le hα1 (by linarith)
              (Or.inr (Or.inr (Or.inl rfl)))
              (by rw [ite_eq_left (by linarith)]; exact ⟨h21', h1α⟩) h).elim
          · rw [hb2_eq, hb1_eq] at h
            exact (not_step_of_gap hβ20.le hβ21 hβ10.le hβ11 h21'.ne
              (θ := (β₂ + β₁) / 2) (by linarith) (by linarith)
              (by rw [ite_eq_left h21']; exact ⟨by linarith, by linarith⟩)
              (Or.inr (by rw [hB_o _ (by linarith) (by linarith), ite_eq_right (not_lt.mpr h21'.le)]
                          rintro (hx | hx) <;> linarith)) h).elim
          · exact (h.2.2.1 rfl).elim
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hs1
        · exact hs2
    have hcard4 : ((D s).circle ∩ vertexSet D).ncard = 4 :=
      circle_card_of_four_eq ha12 ha1b1 ha1b2 ha2b1 ha2b2 hb12 fun z => by
        constructor
        · intro hz; rcases (hvs_mem z).mp hz with ⟨h | h, _⟩ | ⟨h | h, _⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨ha1_m.1, ha1v⟩
          · exact ⟨ha2_m.1, ha2v⟩
          · exact ⟨hb1_m.1, hb1v⟩
          · exact ⟨hb2_m.1, hb2v⟩
    refine ⟨fun u v h => by
        rcases (hiff u v).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl rfl, Or.inr rfl⟩
        · exact ⟨Or.inr rfl, Or.inl rfl⟩,
      fun u _ hor => by
        rcases hor with rfl | rfl
        · exact ⟨b₂, hs1, fun v hv => by
            rcases (hiff a₁ v).mp hv with ⟨_, rfl⟩ | ⟨h, _⟩
            · rfl
            · exact (ha1b1 h).elim⟩
        · exact ⟨a₂, hs2, fun v hv => by
            rcases (hiff b₁ v).mp hv with ⟨h, _⟩ | ⟨_, rfl⟩
            · exact (ha1b1.symm h).elim
            · rfl⟩,
      fun u hor v hv => by
        rcases (hiff u v).mp hv with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rcases hor with h | h
          · exact ha12 h
          · exact ha1b2 h
        · rcases hor with h | h
          · exact ha2b1.symm h
          · exact hb12 h, ?_,
      fun u₁ v₁ u₂ v₂ h1 h2 hne => by
        rcases (hiff u₁ v₁).mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases (hiff u₂ v₂).mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hne rfl).elim
        · rw [ha1_eq, hb2_eq, hb1_eq, ha2_eq]
          exact openArc_disj_of_le le_rfl h2pi hβ20.le hβ21 hβ10.le hβ11 hα0.le hα1
            hβ20 h1α (Or.inl h21'.le)
        · rw [hb1_eq, ha2_eq, ha1_eq, hb2_eq]
          exact openArc_disj_of_le hβ10.le hβ11 hα0.le hα1 le_rfl h2pi hβ20.le hβ21
            h1α hβ20 (Or.inr h21'.le)
        · exact (hne rfl).elim,
      fun u v h => step_no_vertex_in_open h,
      fun hc => by omega,
      fun _ => ⟨hs1, hs2⟩⟩
    ext z
    simp only [mem_iUnion, mem_ofPred_eq, hiff, Prod.exists]
    rw [hov_eq]
    constructor
    · rintro ⟨hzs, hzj, hzk⟩
      obtain ⟨θ, hθ0, hθ1, hz_eq⟩ := circle_exists_angle' ha1_m.1 hzs
      rw [show z = p θ from hz_eq] at hzj hzk ⊢
      have hleA := (hA_c θ hθ0 hθ1).mp hzj
      have hleB := (hB_c θ hθ0 hθ1).mp hzk
      rw [ite_eq_right (not_lt.mpr h21'.le)] at hleB
      rcases hleB with hθb | hθb
      · refine ⟨b₁, a₂, Or.inr ⟨rfl, rfl⟩, ?_⟩
        rw [show closedCCWArc (D s) b₁ a₂ = closedCCWArc (D s) (p β₁) (p α) by
          rw [hb1_eq, ha2_eq]]
        exact (hclosed_iff hβ10.le hβ11 hα0.le hα1 h1α hθ0 hθ1).mpr ⟨hθb, hleA⟩
      · refine ⟨a₁, b₂, Or.inl ⟨rfl, rfl⟩, ?_⟩
        rw [show closedCCWArc (D s) a₁ b₂ = closedCCWArc (D s) (p 0) (p β₂) by
          rw [ha1_eq, hb2_eq]]
        exact (hclosed_iff le_rfl h2pi hβ20.le hβ21 hβ20 hθ0 hθ1).mpr ⟨hθ0, hθb⟩
    · rintro ⟨u, v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hz⟩
      · have hzc : z ∈ (D s).circle := by
          obtain ⟨θ, _, _, rfl⟩ := hz; exact mem_circle_of_rot ha1_m.1 θ
        obtain ⟨θ, hθ0, hθ1, hz_eq⟩ := circle_exists_angle' ha1_m.1 hzc
        rw [show z = p θ from hz_eq] at hz ⊢
        rw [show closedCCWArc (D s) a₁ b₂ = closedCCWArc (D s) (p 0) (p β₂) by
          rw [ha1_eq, hb2_eq]] at hz
        have ⟨_, hθb⟩ := (hclosed_iff le_rfl h2pi hβ20.le hβ21 hβ20 hθ0 hθ1).mp hz
        refine ⟨hp_mem θ, (hA_c θ hθ0 hθ1).mpr (by linarith), ?_⟩
        rw [hB_c θ hθ0 hθ1, ite_eq_right (not_lt.mpr h21'.le)]; exact Or.inr hθb
      · have hzc : z ∈ (D s).circle := by
          obtain ⟨θ, _, _, rfl⟩ := hz; exact mem_circle_of_rot hb1_m.1 θ
        obtain ⟨θ, hθ0, hθ1, hz_eq⟩ := circle_exists_angle' ha1_m.1 hzc
        rw [show z = p θ from hz_eq] at hz ⊢
        rw [show closedCCWArc (D s) b₁ a₂ = closedCCWArc (D s) (p β₁) (p α) by
          rw [hb1_eq, ha2_eq]] at hz
        have ⟨hθ1', hθ2'⟩ := (hclosed_iff hβ10.le hβ11 hα0.le hα1 h1α hθ0 hθ1).mp hz
        refine ⟨hp_mem θ, (hA_c θ hθ0 hθ1).mpr hθ2', ?_⟩
        rw [hB_c θ hθ0 hθ1, ite_eq_right (not_lt.mpr h21'.le)]; exact Or.inl hθ1'

/-! ### Theorem 3: Unique outgoing boundary arc from every vertex -/

private lemma existsUnique_step_of_pair {D : Fin 3 → Disk} (hR : ReducedConfig D)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {u : ℂ} (hu : u ∈ pairVertices D i j k) :
    ∃! sv : Fin 3 × ℂ, IsBoundaryArcStep D sv.1 u sv.2 := by
  have ⟨hij1, hij2⟩ := hR.1 i j hij
  have ⟨hji1, hji2⟩ := hR.1 j i hij.symm
  have hu_v : u ∈ vertexSet D := by
    have : u ∈ (D i).circle ∩ vertexSet D := by
      rw [circle_inter_vertexSet_eq' hij hjk hik]; exact Or.inl hu
    exact this.2
  have hnot_k : ∀ v : ℂ, ¬ IsBoundaryArcStep D k u v := fun v hv =>
    hR.2 i j k hij hjk hik u hu.1.1 hu.1.2 hv.2.2.2.1
  have hspec_i := circle_step_spec hR hij hjk hik
  have hspec_j := circle_step_spec hR hij.symm hik hjk
  have hpair := circle_inter_eq_pair hij1 hij2
  have hu_cases : u = crossingLeft (D i) (D j) ∨ u = crossingRight (D i) (D j) := by
    have := hpair ▸ hu.1; simpa using this
  rcases hu_cases with hL | hR'
  · have hRj : u = crossingRight (D j) (D i) := by
      rw [hL, crossingLeft_symm hji1 hji2]
    obtain ⟨v, hv, huniq⟩ := hspec_j.existsUnique_of_entry u hu_v (Or.inl hRj)
    refine ⟨(j, v), hv, fun ⟨s, w⟩ hsw => ?_⟩
    have hsi : s = j := by
      by_contra hne
      rcases fin3_third_eq hij.symm hik hjk hne with rfl | rfl
      · exact hspec_i.not_step_of_exit u (Or.inl hL) w hsw
      · exact hnot_k w hsw
    subst hsi
    exact Prod.ext rfl (huniq w hsw)
  · have hLj : u = crossingLeft (D j) (D i) := by
      rw [hR', ← crossingLeft_symm hij1 hij2]
    obtain ⟨v, hv, huniq⟩ := hspec_i.existsUnique_of_entry u hu_v (Or.inl hR')
    refine ⟨(i, v), hv, fun ⟨s, w⟩ hsw => ?_⟩
    have hsi : s = i := by
      by_contra hne
      rcases fin3_third_eq hij hjk hik hne with rfl | rfl
      · exact hspec_j.not_step_of_exit u (Or.inl hLj) w hsw
      · exact hnot_k w hsw
    subst hsi
    exact Prod.ext rfl (huniq w hsw)

/-- **Unique outgoing boundary arc from every vertex** (Paper Sect. 2.2, L193–201):
in any reduced configuration, every vertex `u ∈ vertexSet D` has a unique outgoing pair `(s, v)`
satisfying `IsBoundaryArcStep D s u v`. -/
theorem existsUnique_boundaryArcStep {D : Fin 3 → Disk} (hR : ReducedConfig D)
    {u : ℂ} (hu : u ∈ vertexSet D) :
    ∃! sv : Fin 3 × ℂ, IsBoundaryArcStep D sv.1 u sv.2 := by
  rcases hu with (h01 | h02) | h12
  · exact existsUnique_step_of_pair hR (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) h01
  · exact existsUnique_step_of_pair hR (i := 0) (j := 2) (k := 1)
      (by decide) (by decide) (by decide) h02
  · exact existsUnique_step_of_pair hR (i := 1) (j := 2) (k := 0)
      (by decide) (by decide) (by decide) h12

/-! ### Cycle helper lemmas -/

private def mkBoundaryArcOfStep {D : Fin 3 → Disk} {s : Fin 3} {u v : ℂ}
    (hstep : IsBoundaryArcStep D s u v) : BoundaryArc D where
  idx := s
  startPt := u
  endPt := v
  angle := arcAngle (u - (D s).center) (v - (D s).center)
  start_on := hstep.2.2.2.1
  end_on := hstep.2.2.2.2.1
  angle_pos := arcAngle_pos _ _
  angle_le := arcAngle_le_two_pi _ _
  end_eq := end_eq_of_mem_circle hstep.2.2.2.1 hstep.2.2.2.2.1

private lemma boundaryArc_eval_mem_closedCCWArc {D : Fin 3 → Disk} (A : BoundaryArc D)
    (hangle : A.angle = arcAngle (A.startPt - (D A.idx).center) (A.endPt - (D A.idx).center))
    {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    A.eval s ∈ closedCCWArc (D A.idx) A.startPt A.endPt := by
  refine ⟨s * A.angle, mul_nonneg h0 A.angle_pos.le, ?_, rfl⟩
  rw [← hangle]
  exact mul_le_of_le_one_left A.angle_pos.le h1

private lemma boundaryArc_eval_mem_openCCWArc {D : Fin 3 → Disk} (A : BoundaryArc D)
    (hangle : A.angle = arcAngle (A.startPt - (D A.idx).center) (A.endPt - (D A.idx).center))
    {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    A.eval s ∈ openCCWArc (D A.idx) A.startPt A.endPt := by
  refine ⟨s * A.angle, mul_pos h0 A.angle_pos, ?_, rfl⟩
  rw [← hangle]
  exact mul_lt_of_lt_one_left A.angle_pos h1

private lemma boundaryArc_eval_zero {D : Fin 3 → Disk} (A : BoundaryArc D) :
    A.eval 0 = A.startPt := by
  simp [BoundaryArc.eval]

private lemma boundaryArc_eval_one {D : Fin 3 → Disk} (A : BoundaryArc D) :
    A.eval 1 = A.endPt := by
  simp [BoundaryArc.eval, ← A.end_eq]

private lemma boundaryCycle_param_eq_eval {D : Fin 3 → Disk} {n : ℕ} (C : BoundaryCycle D n)
    (k : Fin n) {t : ℝ} (h0 : (k.val : ℝ) ≤ t) (h1 : t ≤ (k.val + 1 : ℝ)) :
    C.param t = (C.arcs k).eval (t - (k.val : ℝ)) := by
  by_cases hlt : t < (k.val + 1 : ℝ)
  · have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg _) h0
    have htn : t < (n : ℝ) := lt_of_lt_of_le hlt (by exact_mod_cast k.isLt)
    have hfl : Nat.floor t = k.val := by
      rw [Nat.floor_eq_iff ht0]
      exact ⟨h0, by simpa only [Nat.cast_add, Nat.cast_one] using hlt⟩
    unfold BoundaryCycle.param
    rw [dite_eq_left ⟨ht0, htn⟩]
    simp only [hfl, Fin.eta]
  · have heq : t = (k.val + 1 : ℝ) := le_antisymm h1 (not_lt.mp hlt)
    rw [heq, show ((k.val : ℝ) + 1) - (k.val : ℝ) = 1 by ring, boundaryArc_eval_one, C.closed k]
    unfold BoundaryCycle.param
    by_cases hlast : k.val + 1 < n
    · have ht0 : 0 ≤ (k.val + 1 : ℝ) := by positivity
      have htn : (k.val + 1 : ℝ) < (n : ℝ) := by exact_mod_cast hlast
      rw [dite_eq_left ⟨ht0, htn⟩]
      have hfl : Nat.floor ((k.val : ℝ) + 1) = k.val + 1 := by
        rw [Nat.floor_eq_iff ht0]; exact ⟨by norm_cast, by push_cast; linarith⟩
      have hmod : (k.val + 1) % n = k.val + 1 := Nat.mod_eq_of_lt hlast
      simp only [hfl, hmod, Nat.cast_add, Nat.cast_one, sub_self, boundaryArc_eval_zero]
    · have hk_eq : k.val + 1 = n := le_antisymm k.isLt (not_lt.mp hlast)
      have hnot : ¬ (0 ≤ (k.val + 1 : ℝ) ∧ (k.val + 1 : ℝ) < (n : ℝ)) := fun ⟨_, hh⟩ => by
        have hcast : ((k.val + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hk_eq
        push_cast at hcast; linarith
      rw [dite_eq_right hnot]
      have hmod : (k.val + 1) % n = 0 := by rw [hk_eq, Nat.mod_self]
      simp only [hmod]

private lemma norm_exp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have heq : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        ((2 * Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I := by
    have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : (1 : ℂ) =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; simp
    have hdiff : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ)) =
        ((2 * Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, mul_comm Complex.I, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    calc Complex.exp (Complex.I * (θ : ℂ)) - 1
        = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ))) := by
            rw [h1, h2]; ring
      _ = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
            (((2 * Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I) := by rw [hdiff]
      _ = _ := by ring
  rw [heq, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have := Real.abs_sin_le_abs (x := θ / 2)
  linarith [abs_div θ 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma boundaryArc_eval_dist_le {D : Fin 3 → Disk} (A : BoundaryArc D) (s₁ s₂ : ℝ) :
    dist (A.eval s₁) (A.eval s₂) ≤ (D A.idx).radius * A.angle * |s₁ - s₂| := by
  rw [Complex.dist_eq]
  have hsub : A.eval s₁ - A.eval s₂ =
      (A.startPt - (D A.idx).center) * Complex.exp (Complex.I * ((s₂ * A.angle : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (((s₁ - s₂) * A.angle : ℝ) : ℂ)) - 1) := by
    unfold BoundaryArc.eval
    have hexp : Complex.exp (Complex.I * ((s₁ * A.angle : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((s₂ * A.angle : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((s₁ - s₂) * A.angle : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  rw [hsub, norm_mul, norm_mul, sub_norm_of_mem_circle' A.start_on,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  calc (D A.idx).radius * ‖Complex.exp (Complex.I * (((s₁ - s₂) * A.angle : ℝ) : ℂ)) - 1‖
      ≤ (D A.idx).radius * |(s₁ - s₂) * A.angle| :=
        mul_le_mul_of_nonneg_left (norm_exp_I_sub_one_le _) (D A.idx).radius_pos.le
    _ = (D A.idx).radius * A.angle * |s₁ - s₂| := by
        rw [abs_mul, abs_of_pos A.angle_pos]; ring

private lemma boundaryCycle_param_ac {D : Fin 3 → Disk} {n : ℕ} (C : BoundaryCycle D n) :
    AbsolutelyContinuousOnInterval C.param 0 (n : ℝ) := by
  let L : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, C.hn⟩⟩)
    (fun i : Fin n => (D (C.arcs i).idx).radius * (C.arcs i).angle)
  have hL_nonneg : 0 ≤ L := by
    have h0 : 0 ≤ (D (C.arcs ⟨0, C.hn⟩).idx).radius * (C.arcs ⟨0, C.hn⟩).angle :=
      mul_nonneg (D _).radius_pos.le (C.arcs _).angle_pos.le
    exact le_trans h0 (Finset.le_sup' (f := fun i : Fin n =>
      (D (C.arcs i).idx).radius * (C.arcs i).angle) (Finset.mem_univ _))
  have hpiece (k : Fin n) {t₁ t₂ : ℝ} (h10 : (k.val : ℝ) ≤ t₁) (h11 : t₁ ≤ (k.val + 1 : ℝ))
      (h20 : (k.val : ℝ) ≤ t₂) (h21 : t₂ ≤ (k.val + 1 : ℝ)) :
      dist (C.param t₁) (C.param t₂) ≤ L * |t₁ - t₂| := by
    rw [boundaryCycle_param_eq_eval C k h10 h11, boundaryCycle_param_eq_eval C k h20 h21]
    have hleL : (D (C.arcs k).idx).radius * (C.arcs k).angle ≤ L :=
      Finset.le_sup' (f := fun i : Fin n => (D (C.arcs i).idx).radius * (C.arcs i).angle)
        (Finset.mem_univ k)
    calc dist ((C.arcs k).eval (t₁ - k.val)) ((C.arcs k).eval (t₂ - k.val))
        ≤ (D (C.arcs k).idx).radius * (C.arcs k).angle * |(t₁ - k.val) - (t₂ - k.val)| :=
          boundaryArc_eval_dist_le _ _ _
      _ = (D (C.arcs k).idx).radius * (C.arcs k).angle * |t₁ - t₂| := by congr 2; ring
      _ ≤ L * |t₁ - t₂| := by gcongr
  have hstep : ∀ (d : ℕ) {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ (n : ℝ) →
      Nat.floor t₂ - Nat.floor t₁ ≤ d →
      dist (C.param t₁) (C.param t₂) ≤ L * (t₂ - t₁) := by
    intro d
    induction d with
    | zero =>
      intro t₁ t₂ h10 h12 h2n hd
      by_cases ht2 : t₂ = (n : ℝ)
      · by_cases ht1 : t₁ = (n : ℝ)
        · subst ht1 ht2; simp
        · have hk1 : Nat.floor t₁ < n :=
            (Nat.floor_lt h10).mpr (lt_of_le_of_ne (h12.trans h2n) ht1)
          have hfl2 : Nat.floor t₂ = n := by rw [ht2, Nat.floor_natCast]
          have hlast : Nat.floor t₁ = n - 1 := by omega
          have h1k : (Nat.floor t₁ : ℝ) ≤ t₁ := Nat.floor_le h10
          have h2k : t₂ ≤ (Nat.floor t₁ + 1 : ℝ) := by
            rw [ht2, hlast]; exact_mod_cast (by omega : n ≤ n - 1 + 1)
          have h := hpiece ⟨Nat.floor t₁, hk1⟩ h1k (h12.trans h2k) (h1k.trans h12) h2k
          rwa [abs_of_nonpos (by linarith), neg_sub] at h
      · have ht2_lt : t₂ < (n : ℝ) := lt_of_le_of_ne h2n ht2
        have hfl_eq : Nat.floor t₁ = Nat.floor t₂ :=
          le_antisymm (Nat.floor_mono h12) (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hd))
        have hk : Nat.floor t₁ < n := (Nat.floor_lt h10).mpr (lt_of_le_of_lt h12 ht2_lt)
        have h1k : (Nat.floor t₁ : ℝ) ≤ t₁ := Nat.floor_le h10
        have h2k : t₂ ≤ (Nat.floor t₁ + 1 : ℝ) := by
          rw [hfl_eq]; exact (Nat.lt_floor_add_one t₂).le
        have h := hpiece ⟨Nat.floor t₁, hk⟩ h1k (h12.trans h2k) (h1k.trans h12) h2k
        rwa [abs_of_nonpos (by linarith), neg_sub] at h
    | succ d ih =>
      intro t₁ t₂ h10 h12 h2n hd
      by_cases hsame : Nat.floor t₂ - Nat.floor t₁ ≤ d
      · exact ih h10 h12 h2n hsame
      · have hlt_fl : Nat.floor t₁ < Nat.floor t₂ := by omega
        set m : ℝ := (Nat.floor t₁ + 1 : ℝ)
        have hm1 : t₁ < m := Nat.lt_floor_add_one t₁
        have hm2 : m ≤ t₂ := by
          have hle_cast : ((Nat.floor t₁ + 1 : ℕ) : ℝ) ≤ (Nat.floor t₂ : ℝ) := by
            exact_mod_cast hlt_fl
          exact le_trans (by simpa only [m, Nat.cast_add, Nat.cast_one] using hle_cast)
            (Nat.floor_le (h10.trans h12))
        have hfl_m : Nat.floor m = Nat.floor t₁ + 1 := by
          rw [show m = ((Nat.floor t₁ + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
        have hk1 : Nat.floor t₁ < n := by
          have h1 : Nat.floor t₁ + 1 ≤ Nat.floor t₂ := hlt_fl
          have h2 : Nat.floor t₂ ≤ n := Nat.floor_le_of_le h2n
          omega
        have hd_left := hpiece ⟨Nat.floor t₁, hk1⟩ (Nat.floor_le h10) hm1.le
          (le_trans (Nat.floor_le h10) hm1.le) le_rfl
        rw [abs_of_nonpos (by linarith), neg_sub] at hd_left
        have hd_right := ih (by linarith) hm2 h2n (by rw [hfl_m]; omega)
        calc dist (C.param t₁) (C.param t₂)
            ≤ dist (C.param t₁) (C.param m) + dist (C.param m) (C.param t₂) := dist_triangle _ _ _
          _ ≤ L * (m - t₁) + L * (t₂ - m) := add_le_add hd_left hd_right
          _ = L * (t₂ - t₁) := by ring
  have hlip : LipschitzOnWith L.toNNReal C.param (uIcc 0 (n : ℝ)) := by
    rw [uIcc_of_le (Nat.cast_nonneg n), lipschitzOnWith_iff_dist_le_mul]
    intro t₁ ht₁ t₂ ht₂
    rw [Real.coe_toNNReal L hL_nonneg]
    rcases le_total t₁ t₂ with hle | hle
    · rw [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]
      exact hstep (Nat.floor t₂ - Nat.floor t₁) ht₁.1 hle ht₂.2 le_rfl
    · rw [dist_comm, Real.dist_eq, abs_of_nonneg (by linarith)]
      exact hstep (Nat.floor t₁ - Nat.floor t₂) ht₂.1 hle ht₁.2 le_rfl
  exact hlip.absolutelyContinuousOnInterval

private lemma finish_boundaryCycle {D : Fin 3 → Disk} (hR : ReducedConfig D)
    {n : ℕ} (C : BoundaryCycle D n)
    (hstep : ∀ i : Fin n, IsBoundaryArcStep D (C.arcs i).idx (C.arcs i).startPt (C.arcs i).endPt)
    (hangle : ∀ i : Fin n, (C.arcs i).angle =
      arcAngle ((C.arcs i).startPt - (D (C.arcs i).idx).center)
        ((C.arcs i).endPt - (D (C.arcs i).idx).center))
    (hrange : Set.range (fun i : Fin n => (C.arcs i).startPt) = vertexSet D)
    (hinj : Function.Injective (fun i : Fin n => (C.arcs i).startPt)) :
    (∀ i : Fin n,
      IsBoundaryArcStep D (C.arcs i).idx (C.arcs i).startPt (C.arcs i).endPt ∧
      (C.arcs i).angle =
        arcAngle ((C.arcs i).startPt - (D (C.arcs i).idx).center)
          ((C.arcs i).endPt - (D (C.arcs i).idx).center) ∧
      (C.arcs i).angle < 2 * Real.pi) ∧
    (Set.range (fun i : Fin n => (C.arcs i).startPt) = vertexSet D) ∧
    (Function.Injective (fun i : Fin n => (C.arcs i).startPt)) ∧
    AbsolutelyContinuousOnInterval C.param 0 (n : ℝ) ∧
    C.param 0 = C.param (n : ℝ) ∧
    InjOn C.param (Ico 0 (n : ℝ)) ∧
    C.param '' uIcc 0 (n : ℝ) = frontier (overlap3 D) := by
  have hlt2pi (i : Fin n) : (C.arcs i).angle < 2 * Real.pi := by
    rw [hangle i]
    exact arcAngle_lt_two_pi (C.arcs i).start_on (C.arcs i).end_on (hstep i).2.2.1
  have hclosed_param : C.param 0 = C.param (n : ℝ) := by
    unfold BoundaryCycle.param
    have h0 : 0 ≤ (0 : ℝ) ∧ (0 : ℝ) < (n : ℝ) := ⟨le_rfl, by exact_mod_cast C.hn⟩
    have hn : ¬ (0 ≤ (n : ℝ) ∧ (n : ℝ) < (n : ℝ)) := fun ⟨_, h⟩ => lt_irrefl _ h
    rw [dite_eq_left h0, dite_eq_right hn]
    simp [boundaryArc_eval_zero]
  have hparam_inj : InjOn C.param (Ico 0 (n : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    set k₁ : Fin n := ⟨Nat.floor t₁, (Nat.floor_lt ht₁.1).mpr ht₁.2⟩
    set k₂ : Fin n := ⟨Nat.floor t₂, (Nat.floor_lt ht₂.1).mpr ht₂.2⟩
    set s₁ : ℝ := t₁ - (k₁.val : ℝ)
    set s₂ : ℝ := t₂ - (k₂.val : ℝ)
    have hs10 : 0 ≤ s₁ := sub_nonneg.mpr (Nat.floor_le ht₁.1)
    have hs11 : s₁ < 1 := by
      have := Nat.lt_floor_add_one t₁; simp only [s₁, k₁]; linarith
    have hs20 : 0 ≤ s₂ := sub_nonneg.mpr (Nat.floor_le ht₂.1)
    have hs21 : s₂ < 1 := by
      have := Nat.lt_floor_add_one t₂; simp only [s₂, k₂]; linarith
    have he1 : C.param t₁ = (C.arcs k₁).eval s₁ := by
      unfold BoundaryCycle.param; rw [dite_eq_left ⟨ht₁.1, ht₁.2⟩]
    have he2 : C.param t₂ = (C.arcs k₂).eval s₂ := by
      unfold BoundaryCycle.param; rw [dite_eq_left ⟨ht₂.1, ht₂.2⟩]
    rw [he1, he2] at heq
    by_cases hk : k₁ = k₂
    · rw [hk] at heq
      have hmul : ((C.arcs k₂).startPt - (D (C.arcs k₂).idx).center) *
          Complex.exp (Complex.I * ((s₁ * (C.arcs k₂).angle : ℝ) : ℂ)) =
          ((C.arcs k₂).startPt - (D (C.arcs k₂).idx).center) *
          Complex.exp (Complex.I * ((s₂ * (C.arcs k₂).angle : ℝ) : ℂ)) := by
        unfold BoundaryArc.eval at heq; linear_combination heq
      have hexp := mul_left_cancel₀ (sub_ne_zero_of_mem_circle' (C.arcs k₂).start_on) hmul
      have hmul_eq := angle_eq_of_exp_eq'
        (mul_nonneg hs10 (C.arcs k₂).angle_pos.le)
        (lt_trans (mul_lt_of_lt_one_left (C.arcs k₂).angle_pos hs11) (hlt2pi k₂))
        (mul_nonneg hs20 (C.arcs k₂).angle_pos.le)
        (lt_trans (mul_lt_of_lt_one_left (C.arcs k₂).angle_pos hs21) (hlt2pi k₂))
        hexp
      have hs_eq : s₁ = s₂ := mul_right_cancel₀ (C.arcs k₂).angle_pos.ne' hmul_eq
      have hkeq : (k₁.val : ℝ) = (k₂.val : ℝ) := by exact_mod_cast congrArg Fin.val hk
      simp only [s₁, s₂] at hs_eq; linarith
    · exfalso
      by_cases h1z : s₁ = 0
      · rw [h1z, boundaryArc_eval_zero] at heq
        by_cases h2z : s₂ = 0
        · rw [h2z, boundaryArc_eval_zero] at heq
          exact hk (hinj heq)
        · have hopen := boundaryArc_eval_mem_openCCWArc (C.arcs k₂) (hangle k₂)
            (lt_of_le_of_ne hs20 (Ne.symm h2z)) hs21
          rw [← heq] at hopen
          obtain ⟨j, l, hsj, hjl, hsl, _⟩ := fin3_other_ne (s := (C.arcs k₂).idx)
          exact (circle_step_spec hR hsj hjl hsl).no_vertex_in_openArc
            _ _ (hstep k₂) _ (hstep k₁).1 hopen
      · by_cases h2z : s₂ = 0
        · rw [h2z, boundaryArc_eval_zero] at heq
          have hopen := boundaryArc_eval_mem_openCCWArc (C.arcs k₁) (hangle k₁)
            (lt_of_le_of_ne hs10 (Ne.symm h1z)) hs11
          rw [heq] at hopen
          obtain ⟨j, l, hsj, hjl, hsl, _⟩ := fin3_other_ne (s := (C.arcs k₁).idx)
          exact (circle_step_spec hR hsj hjl hsl).no_vertex_in_openArc
            _ _ (hstep k₁) _ (hstep k₂).1 hopen
        · have ho1 := boundaryArc_eval_mem_openCCWArc (C.arcs k₁) (hangle k₁)
            (lt_of_le_of_ne hs10 (Ne.symm h1z)) hs11
          have ho2 := boundaryArc_eval_mem_openCCWArc (C.arcs k₂) (hangle k₂)
            (lt_of_le_of_ne hs20 (Ne.symm h2z)) hs21
          rw [heq] at ho1
          by_cases hidx : (C.arcs k₁).idx = (C.arcs k₂).idx
          · obtain ⟨j, l, hsj, hjl, hsl, _⟩ := fin3_other_ne (s := (C.arcs k₂).idx)
            have hs1' : IsBoundaryArcStep D (C.arcs k₂).idx (C.arcs k₁).startPt (C.arcs k₁).endPt :=
              hidx ▸ hstep k₁
            have hdisj := (circle_step_spec hR hsj hjl hsl).openArc_disjoint
              _ _ _ _ hs1' (hstep k₂) (fun h => hk (hinj h))
            exact Set.disjoint_left.mp hdisj (hidx ▸ ho1) ho2
          · have hz_c1 : (C.arcs k₂).eval s₂ ∈ (D (C.arcs k₁).idx).circle := by
              obtain ⟨θ, _, _, hze⟩ := ho1
              rw [hze]; exact mem_circle_of_rot (C.arcs k₁).start_on θ
            have hz_in := (openCCWArc_subset_openDisk_iff_midpoint (C.arcs k₂).start_on
              (C.arcs k₂).end_on (hstep k₂).2.2.1
              ((hstep k₂).2.2.2.2.2.1 (C.arcs k₁).idx hidx)).mpr
              ((hstep k₂).2.2.2.2.2.2 (C.arcs k₁).idx hidx) ho2
            have hd1 : dist ((C.arcs k₂).eval s₂) (D (C.arcs k₁).idx).center =
                (D (C.arcs k₁).idx).radius := hz_c1
            have hd2 : dist ((C.arcs k₂).eval s₂) (D (C.arcs k₁).idx).center <
                (D (C.arcs k₁).idx).radius := hz_in
            linarith
  have himage : C.param '' uIcc 0 (n : ℝ) = frontier (overlap3 D) := by
    rw [uIcc_of_le (Nat.cast_nonneg n)]
    ext z
    constructor
    · rintro ⟨t, ⟨ht0, htn⟩, rfl⟩
      by_cases hlt : t < (n : ℝ)
      · set k : Fin n := ⟨Nat.floor t, (Nat.floor_lt ht0).mpr hlt⟩
        have hs0 : 0 ≤ t - (k.val : ℝ) := sub_nonneg.mpr (Nat.floor_le ht0)
        have hs1 : t - (k.val : ℝ) ≤ 1 := by
          have := Nat.lt_floor_add_one t; simp only [k]; linarith
        have hev : C.param t = (C.arcs k).eval (t - (k.val : ℝ)) :=
          boundaryCycle_param_eq_eval C k (Nat.floor_le ht0) (Nat.lt_floor_add_one t).le
        rw [hev]
        exact closedCCWArc_subset_frontier_of_step hR (hstep k)
          (boundaryArc_eval_mem_closedCCWArc (C.arcs k) (hangle k) hs0 hs1)
      · have heq : t = (n : ℝ) := le_antisymm htn (not_lt.mp hlt)
        rw [heq, ← hclosed_param]
        have h0 : C.param 0 = (C.arcs ⟨0, C.hn⟩).startPt := by
          unfold BoundaryCycle.param
          rw [dite_eq_left ⟨le_rfl, by exact_mod_cast C.hn⟩]
          simp [boundaryArc_eval_zero]
        rw [h0]
        have hmem0 : (C.arcs ⟨0, C.hn⟩).startPt ∈
            closedCCWArc (D (C.arcs ⟨0, C.hn⟩).idx) (C.arcs ⟨0, C.hn⟩).startPt
              (C.arcs ⟨0, C.hn⟩).endPt := by
          have hm := boundaryArc_eval_mem_closedCCWArc (C.arcs ⟨0, C.hn⟩) (hangle _)
            le_rfl zero_le_one
          rwa [boundaryArc_eval_zero] at hm
        exact closedCCWArc_subset_frontier_of_step hR (hstep ⟨0, C.hn⟩) hmem0
    · intro hfr
      have hcl : IsClosed (overlap3 D) :=
        (isClosed_closedBall.inter isClosed_closedBall).inter isClosed_closedBall
      have hz_ov : z ∈ overlap3 D := hcl.frontier_subset hfr
      have hex_s : ∃ s : Fin 3, z ∈ (D s).circle := by
        by_contra hno
        push Not at hno
        have hopen (s : Fin 3) : z ∈ (D s).openDisk := by
          have hle : dist z (D s).center ≤ (D s).radius := by
            fin_cases s
            · exact hz_ov.1.1
            · exact hz_ov.1.2
            · exact hz_ov.2
          exact lt_of_le_of_ne hle (hno s)
        have hsub : (D 0).openDisk ∩ (D 1).openDisk ∩ (D 2).openDisk ⊆ interior (overlap3 D) :=
          interior_maximal (fun w hw =>
            ⟨⟨ball_subset_closedBall hw.1.1, ball_subset_closedBall hw.1.2⟩,
              ball_subset_closedBall hw.2⟩)
            ((isOpen_ball.inter isOpen_ball).inter isOpen_ball)
        exact hfr.2 (hsub ⟨⟨hopen 0, hopen 1⟩, hopen 2⟩)
      obtain ⟨s, hzs⟩ := hex_s
      obtain ⟨j, l, hsj, hjl, hsl, _⟩ := fin3_other_ne (s := s)
      have hz_u := (circle_step_spec hR hsj hjl hsl).circle_inter_overlap3_eq
      have hm : z ∈ ⋃ p ∈ {p : ℂ × ℂ | IsBoundaryArcStep D s p.1 p.2},
          closedCCWArc (D s) p.1 p.2 := hz_u ▸ ⟨hzs, hz_ov⟩
      simp only [mem_iUnion, mem_ofPred_eq] at hm
      obtain ⟨⟨u, v⟩, huv_step, hz_arc⟩ := hm
      have hu_rng : u ∈ Set.range (fun i : Fin n => (C.arcs i).startPt) := hrange ▸ huv_step.1
      obtain ⟨k, hk_eq⟩ := hu_rng
      have hk_eq' : (C.arcs k).startPt = u := hk_eq
      have hstep_k : IsBoundaryArcStep D (C.arcs k).idx u (C.arcs k).endPt := by
        rw [← hk_eq']; exact hstep k
      have huniq : ((s, v) : Fin 3 × ℂ) = ((C.arcs k).idx, (C.arcs k).endPt) :=
        (existsUnique_boundaryArcStep hR huv_step.1).unique huv_step hstep_k
      have hs_eq : (C.arcs k).idx = s := (congrArg Prod.fst huniq).symm
      have hv_eq : (C.arcs k).endPt = v := (congrArg Prod.snd huniq).symm
      obtain ⟨θ, hθ0, hθ1, hz_eq⟩ := hz_arc
      have hθ_eq : θ = (θ / (C.arcs k).angle) * (C.arcs k).angle := by
        have := (C.arcs k).angle_pos.ne'; field_simp
      set r := θ / (C.arcs k).angle
      have hr0 : 0 ≤ r := div_nonneg hθ0 (C.arcs k).angle_pos.le
      have hr1 : r ≤ 1 := by
        rw [div_le_one (C.arcs k).angle_pos, hangle k, hs_eq, hk_eq', hv_eq]
        exact hθ1
      refine ⟨(k.val : ℝ) + r, ⟨by positivity, ?_⟩, ?_⟩
      · have : (k.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.isLt
        linarith
      · rw [boundaryCycle_param_eq_eval C k (by linarith) (by linarith)]
        simp only [add_sub_cancel_left, BoundaryArc.eval, hs_eq, hk_eq, ← hθ_eq]
        exact hz_eq.symm
  exact ⟨fun i => ⟨hstep i, hangle i, hlt2pi i⟩, hrange, hinj,
    boundaryCycle_param_ac C, hclosed_param, hparam_inj, himage⟩

/-! ### Theorem 5: Specialised `V = 3` fast path -/

/-- **Specialised `V = 3` characterisation** (Paper Sect. 2.2, L202–204):
when `V = 3`, each circle `C_s` carries exactly two distinct vertices `u, v`, and the midpoint
test alone distinguishes which of the two orientations `u → v` or `v → u` is the boundary arc. -/
theorem walk_V3_fast_path {D : Fin 3 → Disk} (hR : ReducedConfig D) (hV : vertexCount D = 3)
    (s : Fin 3) :
    ∃ u v : ℂ, u ≠ v ∧
      (D s).circle ∩ vertexSet D = {u, v} ∧
      IsBoundaryArcStep D s u v ∧ ¬IsBoundaryArcStep D s v u := by
  obtain ⟨j, k, hsj, hjk, hsk, _⟩ := fin3_other_ne (s := s)
  have ⟨_, _, _, htri⟩ := proposition_V3_triangle hR hV
  have hcard : ((D s).circle ∩ vertexSet D).ncard = 2 := by
    have h1 := (arcCount_spec hR hsj hjk hsk).1
    have ⟨hvf, _, _, _⟩ := vertexSet_finite_and_disjoint hR
    have hsub_j : pairVertices D s j k ⊆ (D s).circle ∩ vertexSet D := by
      rw [circle_inter_vertexSet_eq' hsj hjk hsk]; exact subset_union_left
    have hsub_k : pairVertices D s k j ⊆ (D s).circle ∩ vertexSet D := by
      rw [circle_inter_vertexSet_eq' hsj hjk hsk]; exact subset_union_right
    have hfin : ((D s).circle ∩ vertexSet D).Finite := hvf.subset inter_subset_right
    have h2 : ((D s).circle ∩ vertexSet D).ncard =
        (pairVertices D s j k).ncard + (pairVertices D s k j).ncard := by
      rw [circle_inter_vertexSet_eq' hsj hjk hsk]
      refine Set.ncard_union_eq ?_ (hfin.subset hsub_j) (hfin.subset hsub_k)
      rw [Set.disjoint_left]
      rintro p ⟨⟨hs', hj'⟩, _⟩ ⟨⟨_, hk'⟩, _⟩
      exact hR.2 s j k hsj hjk hsk p hs' hj' hk'
    have h3 := htri s
    omega
  exact (circle_step_spec hR hsj hjk hsk).card2_exists hcard

/-! ### Theorem 6: Specialised `V = 4` fast path -/

/-- **Specialised `V = 4` characterisation** (Paper Sect. 2.2, L204–206):
when `V = 4`, the unique circle `C_i` carrying all four vertices has exactly two boundary arcs
whose endpoints partition the four vertices into two disjoint pairs, while each of `C_j, C_k`
carries two vertices joined by a single boundary arc. -/
theorem walk_V4_fast_path {D : Fin 3 → Disk} (hR : ReducedConfig D) (hV : vertexCount D = 4) :
    ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      ∃ u₁ v₁ u₂ v₂ : ℂ,
        ({u₁, v₁, u₂, v₂} : Set ℂ) = vertexSet D ∧
        u₁ ≠ v₁ ∧ u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧ u₂ ≠ v₂ ∧
        IsBoundaryArcStep D i u₁ v₁ ∧
        IsBoundaryArcStep D j v₁ u₂ ∧
        IsBoundaryArcStep D i u₂ v₂ ∧
        IsBoundaryArcStep D k v₂ u₁ := by
  obtain ⟨i, k, j, hik, hkj, hij, hsub, hpik, hpij, hpkj, _, _, _⟩ :=
    proposition_V4_quadrilateral hR hV
  have ⟨hik1, hik2⟩ := hR.1 i k hik
  have ⟨hki1, hki2⟩ := hR.1 k i hik.symm
  have ⟨hij1, hij2⟩ := hR.1 i j hij
  have ⟨hji1, hji2⟩ := hR.1 j i hij.symm
  set u₁ := crossingRight (D i) (D k)
  set v₂ := crossingLeft (D i) (D k)
  set u₂ := crossingRight (D i) (D j)
  set v₁ := crossingLeft (D i) (D j)
  have hp_ik_eq : pairVertices D i k j = (D i).circle ∩ (D k).circle :=
    Set.eq_of_subset_of_ncard_le inter_subset_left
      (by rw [hpik, ncard_circle_inter_eq_two hik1 hik2])
      (by rw [circle_inter_eq_pair hik1 hik2]; exact Set.toFinite _)
  have hp_ij_eq : pairVertices D i j k = (D i).circle ∩ (D j).circle :=
    Set.eq_of_subset_of_ncard_le inter_subset_left
      (by rw [hpij, ncard_circle_inter_eq_two hij1 hij2])
      (by rw [circle_inter_eq_pair hij1 hij2]; exact Set.toFinite _)
  have hu1_p : u₁ ∈ pairVertices D i k j := by
    rw [hp_ik_eq, circle_inter_eq_pair hik1 hik2]; exact Or.inr rfl
  have hv2_p : v₂ ∈ pairVertices D i k j := by
    rw [hp_ik_eq, circle_inter_eq_pair hik1 hik2]; exact Or.inl rfl
  have hu2_p : u₂ ∈ pairVertices D i j k := by
    rw [hp_ij_eq, circle_inter_eq_pair hij1 hij2]; exact Or.inr rfl
  have hv1_p : v₁ ∈ pairVertices D i j k := by
    rw [hp_ij_eq, circle_inter_eq_pair hij1 hij2]; exact Or.inl rfl
  have hvs_eq : ({u₁, v₁, u₂, v₂} : Set ℂ) = vertexSet D := by
    have heq : (D i).circle ∩ vertexSet D = pairVertices D i k j ∪ pairVertices D i j k :=
      circle_inter_vertexSet_eq' hik hkj hij
    have hci : (D i).circle ∩ vertexSet D = vertexSet D :=
      Set.inter_eq_self_of_subset_right hsub
    rw [← hci, heq, hp_ik_eq, hp_ij_eq, circle_inter_eq_pair hik1 hik2,
      circle_inter_eq_pair hij1 hij2]
    ext z; simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto
  have hne_ik : u₁ ≠ v₂ := (crossingLeft_ne_crossingRight hik1 hik2).symm
  have hne_ij : u₂ ≠ v₁ := (crossingLeft_ne_crossingRight hij1 hij2).symm
  have hne_cross {a b : ℂ} (ha : a ∈ (D i).circle ∩ (D k).circle)
      (hb : b ∈ (D i).circle ∩ (D j).circle) : a ≠ b :=
    fun h => hR.2 i k j hik hkj hij a ha.1 ha.2 (h ▸ hb.2)
  have hu1_v1 : u₁ ≠ v₁ := hne_cross hu1_p.1 hv1_p.1
  have hu1_u2 : u₁ ≠ u₂ := hne_cross hu1_p.1 hu2_p.1
  have hv1_v2 : v₁ ≠ v₂ := (hne_cross hv2_p.1 hv1_p.1).symm
  have hu2_v2 : u₂ ≠ v₂ := (hne_cross hv2_p.1 hu2_p.1).symm
  have hv_mem (z : ℂ) (hz : z ∈ ({u₁, v₁, u₂, v₂} : Set ℂ)) : z ∈ vertexSet D := hvs_eq ▸ hz
  have hcard4 : ((D i).circle ∩ vertexSet D).ncard = 4 := by
    rw [Set.inter_eq_self_of_subset_right hsub]; exact hV
  have ⟨hs_u1_v1, hs_u2_v2⟩ := (circle_step_spec hR hik hkj hij).card4_steps hcard4
  -- On C_j: v₁ = crossingRight (D j) (D i) is entry, u₂ is exit
  have hv1_j : v₁ = crossingRight (D j) (D i) := by
    change crossingLeft (D i) (D j) = crossingRight (D j) (D i)
    exact (crossingLeft_symm hji1 hji2)
  have hspec_j := circle_step_spec hR hij.symm hik hkj.symm
  obtain ⟨wj, hwj_step, _⟩ := hspec_j.existsUnique_of_entry v₁ (hv_mem v₁ (by simp)) (Or.inl hv1_j)
  have hwj_eq : wj = u₂ := by
    have hmem : wj ∈ (D j).circle ∩ vertexSet D := ⟨hwj_step.2.2.2.2.1, hwj_step.2.1⟩
    rw [circle_inter_vertexSet_eq' hij.symm hik hkj.symm, pairVertices_symm' D j k i, hpkj,
      union_empty, pairVertices_symm' D j i k, hp_ij_eq, circle_inter_eq_pair hij1 hij2] at hmem
    rcases hmem with rfl | rfl
    · exact (hwj_step.2.2.1 rfl).elim
    · rfl
  rw [hwj_eq] at hwj_step
  -- On C_k: v₂ = crossingRight (D k) (D i) is entry, u₁ is exit
  have hv2_k : v₂ = crossingRight (D k) (D i) := by
    change crossingLeft (D i) (D k) = crossingRight (D k) (D i)
    exact (crossingLeft_symm hki1 hki2)
  have hspec_k := circle_step_spec hR hik.symm hij hkj
  obtain ⟨wk, hwk_step, _⟩ := hspec_k.existsUnique_of_entry v₂ (hv_mem v₂ (by simp)) (Or.inl hv2_k)
  have hwk_eq : wk = u₁ := by
    have hmem : wk ∈ (D k).circle ∩ vertexSet D := ⟨hwk_step.2.2.2.2.1, hwk_step.2.1⟩
    rw [circle_inter_vertexSet_eq' hik.symm hij hkj, pairVertices_symm' D k i j,
      hpkj, union_empty, hp_ik_eq, circle_inter_eq_pair hik1 hik2] at hmem
    rcases hmem with rfl | rfl
    · exact (hwk_step.2.2.1 rfl).elim
    · rfl
  rw [hwk_eq] at hwk_step
  exact ⟨i, j, k, hij, hkj.symm, hik, u₁, v₁, u₂, v₂, hvs_eq,
    hu1_v1, hu1_u2, hne_ik, hne_ij.symm, hv1_v2, hu2_v2,
    hs_u1_v1, hwj_step, hs_u2_v2, hwk_step⟩

/-! ### Theorem 4: Single CCW cycle tracing `frontier (overlap3 D)` -/

/-- **Single CCW cycle tracing `frontier (overlap3 D)`** (Paper Sect. 2.2, L200–202):
for every reduced configuration with `0 < vertexCount D` (so `V ∈ {2, 3, 4}`), there exists a
`BoundaryCycle D (vertexCount D)` whose arcs are precisely the unique `IsBoundaryArcStep` arcs,
whose start vertices are pairwise distinct and enumerate `vertexSet D`, and whose parametrisation
`C.param` on `[0, V]` is absolutely continuous, simple closed, and traces `frontier (overlap3 D)`
with every arc having angle `< 2π`. -/
theorem exists_boundaryCycle_of_reducedConfig {D : Fin 3 → Disk} (hR : ReducedConfig D)
    (hpos : 0 < vertexCount D) :
    ∃ C : BoundaryCycle D (vertexCount D),
      (∀ i : Fin (vertexCount D),
        IsBoundaryArcStep D (C.arcs i).idx (C.arcs i).startPt (C.arcs i).endPt ∧
        (C.arcs i).angle =
          arcAngle ((C.arcs i).startPt - (D (C.arcs i).idx).center)
            ((C.arcs i).endPt - (D (C.arcs i).idx).center) ∧
        (C.arcs i).angle < 2 * Real.pi) ∧
      (Set.range (fun i : Fin (vertexCount D) => (C.arcs i).startPt) = vertexSet D) ∧
      (Function.Injective (fun i : Fin (vertexCount D) => (C.arcs i).startPt)) ∧
      AbsolutelyContinuousOnInterval C.param 0 (vertexCount D : ℝ) ∧
      C.param 0 = C.param (vertexCount D : ℝ) ∧
      InjOn C.param (Ico 0 (vertexCount D : ℝ)) ∧
      C.param '' uIcc 0 (vertexCount D : ℝ) = frontier (overlap3 D) := by
  have hcases := proposition_vertexCount hR
  rcases hcases with h0 | h2 | h3 | h4
  · omega
  · -- V = 2: lens
    rw [h2]
    obtain ⟨i, j, k, hij, hjk, hik, hvs, hp2, _⟩ := proposition_V2_lens hR h2
    have ⟨hij1, hij2⟩ := hR.1 i j hij
    have ⟨hji1, hji2⟩ := hR.1 j i hij.symm
    set u₁ := crossingRight (D i) (D j)
    set u₂ := crossingLeft (D i) (D j)
    have hpeq : pairVertices D i j k = (D i).circle ∩ (D j).circle :=
      Set.eq_of_subset_of_ncard_le inter_subset_left
        (by rw [hp2, ncard_circle_inter_eq_two hij1 hij2])
        (by rw [circle_inter_eq_pair hij1 hij2]; exact Set.toFinite _)
    have hvs_pair : vertexSet D = {u₁, u₂} := by
      rw [hvs, hpeq, circle_inter_eq_pair hij1 hij2, Set.pair_comm]
    have hu1_v : u₁ ∈ vertexSet D := hvs_pair ▸ Or.inl rfl
    have hu2_v : u₂ ∈ vertexSet D := hvs_pair ▸ Or.inr rfl
    have hne : u₁ ≠ u₂ := (crossingLeft_ne_crossingRight hij1 hij2).symm
    have hspec_i := circle_step_spec hR hij hjk hik
    have hspec_j := circle_step_spec hR hij.symm hik hjk
    obtain ⟨w₁, hw1, _⟩ := hspec_i.existsUnique_of_entry u₁ hu1_v (Or.inl rfl)
    have hw1_eq : w₁ = u₂ := by
      have hm := hw1.2.1; rw [hvs_pair] at hm
      rcases hm with rfl | rfl
      · exact (hw1.2.2.1 rfl).elim
      · rfl
    rw [hw1_eq] at hw1
    have hu2_j : u₂ = crossingRight (D j) (D i) := by
      change crossingLeft (D i) (D j) = crossingRight (D j) (D i)
      exact (crossingLeft_symm hji1 hji2)
    obtain ⟨w₂, hw2, _⟩ := hspec_j.existsUnique_of_entry u₂ hu2_v (Or.inl hu2_j)
    have hw2_eq : w₂ = u₁ := by
      have hm := hw2.2.1; rw [hvs_pair] at hm
      rcases hm with rfl | rfl
      · rfl
      · exact (hw2.2.2.1 rfl).elim
    rw [hw2_eq] at hw2
    let C : BoundaryCycle D 2 := {
      hn := by decide
      arcs := fun t => match t with
        | 0 => mkBoundaryArcOfStep hw1
        | 1 => mkBoundaryArcOfStep hw2
      closed := fun t => by fin_cases t <;> rfl
    }
    refine ⟨C, ?_⟩
    apply finish_boundaryCycle hR C
    · intro t; fin_cases t <;> [exact hw1; exact hw2]
    · intro t; fin_cases t <;> rfl
    · rw [hvs_pair]; ext z
      simp only [mem_range, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl⟩; fin_cases t <;> simp [C, mkBoundaryArcOfStep]
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    · intro a b hab; fin_cases a <;> fin_cases b
      · rfl
      · exact (hne hab).elim
      · exact (hne hab.symm).elim
      · rfl
  · -- V = 3: triangle
    rw [h3]
    have ⟨hp01, hp02, hp12, _⟩ := proposition_V3_triangle hR h3
    obtain ⟨p01, heq01⟩ := Set.ncard_eq_one.mp hp01
    obtain ⟨p02, heq02⟩ := Set.ncard_eq_one.mp hp02
    obtain ⟨p12, heq12⟩ := Set.ncard_eq_one.mp hp12
    have h01_m : p01 ∈ pairVertices D 0 1 2 := heq01 ▸ rfl
    have h02_m : p02 ∈ pairVertices D 0 2 1 := heq02 ▸ rfl
    have h12_m : p12 ∈ pairVertices D 1 2 0 := heq12 ▸ rfl
    have hvs_eq : vertexSet D = {p01, p02, p12} := by
      unfold vertexSet; rw [heq01, heq02, heq12]
      ext z; simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto
    have ⟨_, hd01_02, hd01_12, hd02_12⟩ := vertexSet_finite_and_disjoint hR
    have h01_ne_02 : p01 ≠ p02 := fun h => Set.disjoint_left.mp hd01_02 h01_m (h ▸ h02_m)
    have h01_ne_12 : p01 ≠ p12 := fun h => Set.disjoint_left.mp hd01_12 h01_m (h ▸ h12_m)
    have h02_ne_12 : p02 ≠ p12 := fun h => Set.disjoint_left.mp hd02_12 h02_m (h ▸ h12_m)
    have hc0 : (D 0).circle ∩ vertexSet D = {p01, p02} := by
      rw [circle_inter_vertexSet_eq' (i := 0) (j := 1) (k := 2)
        (by decide) (by decide) (by decide), heq01, heq02]
      ext z; simp; tauto
    have hc1 : (D 1).circle ∩ vertexSet D = {p01, p12} := by
      rw [circle_inter_vertexSet_eq' (i := 1) (j := 0) (k := 2)
        (by decide) (by decide) (by decide), pairVertices_symm' D 1 0 2, heq01, heq12]
      ext z; simp; tauto
    have hc2 : (D 2).circle ∩ vertexSet D = {p02, p12} := by
      rw [circle_inter_vertexSet_eq' (i := 2) (j := 0) (k := 1)
        (by decide) (by decide) (by decide),
        pairVertices_symm' D 2 0 1, pairVertices_symm' D 2 1 0, heq02, heq12]
      ext z; simp; tauto
    have hs0_or : (IsBoundaryArcStep D 0 p01 p02 ∧ ¬ IsBoundaryArcStep D 0 p02 p01) ∨
        (IsBoundaryArcStep D 0 p02 p01 ∧ ¬ IsBoundaryArcStep D 0 p01 p02) := by
      obtain ⟨u, v, _, heq_uv, huv, hnvu⟩ := walk_V3_fast_path hR h3 0
      rw [hc0] at heq_uv
      have h1 : p01 ∈ ({u, v} : Set ℂ) := heq_uv ▸ Or.inl rfl
      have h2 : p02 ∈ ({u, v} : Set ℂ) := heq_uv ▸ Or.inr rfl
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact (h01_ne_02 rfl).elim
      · exact Or.inl ⟨huv, hnvu⟩
      · exact Or.inr ⟨huv, hnvu⟩
      · exact (h01_ne_02 rfl).elim
    rcases hs0_or with ⟨h0_fwd, h0_nfwd⟩ | ⟨h0_rev, _⟩
    · -- p01 →[0] p02, so p02 →[2] p12, so p12 →[1] p01
      obtain ⟨⟨s2, w2⟩, h2_step, _⟩ :=
        existsUnique_boundaryArcStep hR (hvs_eq ▸ by simp : p02 ∈ vertexSet D)
      have hs2_eq : s2 = 2 := by
        fin_cases s2
        · exfalso
          have he : w2 = p01 := by
            have hm : w2 ∈ (D 0).circle ∩ vertexSet D := ⟨h2_step.2.2.2.2.1, h2_step.2.1⟩
            rw [hc0] at hm; rcases hm with rfl | rfl
            · rfl
            · exact (h2_step.2.2.1 rfl).elim
          rw [he] at h2_step
          exact h0_nfwd h2_step
        · exfalso; exact hR.2 0 2 1 (by decide) (by decide) (by decide) p02
            h02_m.1.1 h02_m.1.2 h2_step.2.2.2.1
        · rfl
      subst hs2_eq
      have hw2_eq : w2 = p12 := by
        have hm : w2 ∈ (D 2).circle ∩ vertexSet D := ⟨h2_step.2.2.2.2.1, h2_step.2.1⟩
        rw [hc2] at hm; rcases hm with rfl | rfl
        · exact (h2_step.2.2.1 rfl).elim
        · rfl
      rw [hw2_eq] at h2_step
      obtain ⟨⟨s1, w1⟩, h1_step, _⟩ :=
        existsUnique_boundaryArcStep hR (hvs_eq ▸ by simp : p12 ∈ vertexSet D)
      have hs1_eq : s1 = 1 := by
        fin_cases s1
        · exfalso; exact hR.2 1 2 0 (by decide) (by decide) (by decide) p12
            h12_m.1.1 h12_m.1.2 h1_step.2.2.2.1
        · rfl
        · exfalso
          obtain ⟨u, v, _, heq_uv, huv, hnvu⟩ := walk_V3_fast_path hR h3 2
          rw [hc2] at heq_uv
          have h1 : p02 ∈ ({u, v} : Set ℂ) := heq_uv ▸ Or.inl rfl
          have h2 : p12 ∈ ({u, v} : Set ℂ) := heq_uv ▸ Or.inr rfl
          have hm : w1 ∈ (D 2).circle ∩ vertexSet D := ⟨h1_step.2.2.2.2.1, h1_step.2.1⟩
          rw [hc2] at hm
          rcases hm with rfl | rfl
          · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact h02_ne_12 rfl
            · exact hnvu h1_step
            · exact hnvu h2_step
            · exact h02_ne_12 rfl
          · exact h1_step.2.2.1 rfl
      subst hs1_eq
      have hw1_eq : w1 = p01 := by
        have hm : w1 ∈ (D 1).circle ∩ vertexSet D := ⟨h1_step.2.2.2.2.1, h1_step.2.1⟩
        rw [hc1] at hm; rcases hm with rfl | rfl
        · rfl
        · exact (h1_step.2.2.1 rfl).elim
      rw [hw1_eq] at h1_step
      let C : BoundaryCycle D 3 := {
        hn := by decide
        arcs := fun t => match t with
          | 0 => mkBoundaryArcOfStep h0_fwd
          | 1 => mkBoundaryArcOfStep h2_step
          | 2 => mkBoundaryArcOfStep h1_step
        closed := fun t => by fin_cases t <;> rfl
      }
      refine ⟨C, ?_⟩
      apply finish_boundaryCycle hR C
      · intro t; fin_cases t <;> [exact h0_fwd; exact h2_step; exact h1_step]
      · intro t; fin_cases t <;> rfl
      · rw [hvs_eq]; ext z
        simp only [mem_range, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨t, rfl⟩; fin_cases t <;> simp [C, mkBoundaryArcOfStep]
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
      · intro a b hab; fin_cases a <;> fin_cases b <;>
          first
          | rfl
          | exact (h01_ne_02 hab).elim | exact (h01_ne_02 hab.symm).elim
          | exact (h01_ne_12 hab).elim | exact (h01_ne_12 hab.symm).elim
          | exact (h02_ne_12 hab).elim | exact (h02_ne_12 hab.symm).elim
    · -- p02 →[0] p01, so p01 →[1] p12, so p12 →[2] p02
      obtain ⟨⟨s1, w1⟩, h1_step, _⟩ :=
        existsUnique_boundaryArcStep hR (hvs_eq ▸ by simp : p01 ∈ vertexSet D)
      have hs1_eq : s1 = 1 := by
        fin_cases s1
        · exfalso
          obtain ⟨u, v, _, heq_uv, huv, hnvu⟩ := walk_V3_fast_path hR h3 0
          rw [hc0] at heq_uv
          have h1 : p01 ∈ ({u, v} : Set ℂ) := heq_uv ▸ Or.inl rfl
          have h2 : p02 ∈ ({u, v} : Set ℂ) := heq_uv ▸ Or.inr rfl
          have hm : w1 ∈ (D 0).circle ∩ vertexSet D := ⟨h1_step.2.2.2.2.1, h1_step.2.1⟩
          rw [hc0] at hm
          rcases hm with rfl | rfl
          · exact h1_step.2.2.1 rfl
          · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact h01_ne_02 rfl
            · exact hnvu h0_rev
            · exact hnvu h1_step
            · exact h01_ne_02 rfl
        · rfl
        · exfalso; exact hR.2 0 1 2 (by decide) (by decide) (by decide) p01
            h01_m.1.1 h01_m.1.2 h1_step.2.2.2.1
      subst hs1_eq
      have hw1_eq : w1 = p12 := by
        have hm : w1 ∈ (D 1).circle ∩ vertexSet D := ⟨h1_step.2.2.2.2.1, h1_step.2.1⟩
        rw [hc1] at hm; rcases hm with rfl | rfl
        · exact (h1_step.2.2.1 rfl).elim
        · rfl
      rw [hw1_eq] at h1_step
      obtain ⟨⟨s2, w2⟩, h2_step, _⟩ :=
        existsUnique_boundaryArcStep hR (hvs_eq ▸ by simp : p12 ∈ vertexSet D)
      have hs2_eq : s2 = 2 := by
        fin_cases s2
        · exfalso; exact hR.2 1 2 0 (by decide) (by decide) (by decide) p12
            h12_m.1.1 h12_m.1.2 h2_step.2.2.2.1
        · exfalso
          obtain ⟨u, v, _, heq_uv, huv, hnvu⟩ := walk_V3_fast_path hR h3 1
          rw [hc1] at heq_uv
          have h1 : p01 ∈ ({u, v} : Set ℂ) := heq_uv ▸ Or.inl rfl
          have h2 : p12 ∈ ({u, v} : Set ℂ) := heq_uv ▸ Or.inr rfl
          have hm : w2 ∈ (D 1).circle ∩ vertexSet D := ⟨h2_step.2.2.2.2.1, h2_step.2.1⟩
          rw [hc1] at hm
          rcases hm with rfl | rfl
          · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact h01_ne_12 rfl
            · exact hnvu h2_step
            · exact hnvu h1_step
            · exact h01_ne_12 rfl
          · exact h2_step.2.2.1 rfl
        · rfl
      subst hs2_eq
      have hw2_eq : w2 = p02 := by
        have hm : w2 ∈ (D 2).circle ∩ vertexSet D := ⟨h2_step.2.2.2.2.1, h2_step.2.1⟩
        rw [hc2] at hm; rcases hm with rfl | rfl
        · rfl
        · exact (h2_step.2.2.1 rfl).elim
      rw [hw2_eq] at h2_step
      let C : BoundaryCycle D 3 := {
        hn := by decide
        arcs := fun t => match t with
          | 0 => mkBoundaryArcOfStep h0_rev
          | 1 => mkBoundaryArcOfStep h1_step
          | 2 => mkBoundaryArcOfStep h2_step
        closed := fun t => by fin_cases t <;> rfl
      }
      refine ⟨C, ?_⟩
      apply finish_boundaryCycle hR C
      · intro t; fin_cases t <;> [exact h0_rev; exact h1_step; exact h2_step]
      · intro t; fin_cases t <;> rfl
      · rw [hvs_eq]; ext z
        simp only [mem_range, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨t, rfl⟩; fin_cases t <;> simp [C, mkBoundaryArcOfStep]
        · rintro (rfl | rfl | rfl)
          · exact ⟨1, rfl⟩
          · exact ⟨0, rfl⟩
          · exact ⟨2, rfl⟩
      · intro a b hab; fin_cases a <;> fin_cases b <;>
          first
          | rfl
          | exact (h01_ne_02 hab).elim | exact (h01_ne_02 hab.symm).elim
          | exact (h01_ne_12 hab).elim | exact (h01_ne_12 hab.symm).elim
          | exact (h02_ne_12 hab).elim | exact (h02_ne_12 hab.symm).elim
  · -- V = 4: quadrilateral
    rw [h4]
    obtain ⟨i, j, k, hij, hjk, hik, u₁, v₁, u₂, v₂, hvs,
      h12, h13, h14, h23, h24, h34, hs1, hs2, hs3, hs4⟩ := walk_V4_fast_path hR h4
    let C : BoundaryCycle D 4 := {
      hn := by decide
      arcs := fun t => match t with
        | 0 => mkBoundaryArcOfStep hs1
        | 1 => mkBoundaryArcOfStep hs2
        | 2 => mkBoundaryArcOfStep hs3
        | 3 => mkBoundaryArcOfStep hs4
      closed := fun t => by fin_cases t <;> rfl
    }
    refine ⟨C, ?_⟩
    apply finish_boundaryCycle hR C
    · intro t; fin_cases t <;> assumption
    · intro t; fin_cases t <;> rfl
    · rw [← hvs]; ext z
      simp only [mem_range, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl⟩; fin_cases t <;> simp [C, mkBoundaryArcOfStep]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;>
        first
        | rfl
        | exact (h12 hab).elim | exact (h12 hab.symm).elim
        | exact (h13 hab).elim | exact (h13 hab.symm).elim
        | exact (h14 hab).elim | exact (h14 hab.symm).elim
        | exact (h23 hab).elim | exact (h23 hab.symm).elim
        | exact (h24 hab).elim | exact (h24 hab.symm).elim
        | exact (h34 hab).elim | exact (h34 hab.symm).elim

end Reuleaux
