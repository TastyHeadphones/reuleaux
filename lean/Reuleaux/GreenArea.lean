import Reuleaux.Defs
import Reuleaux.Prelim
import Reuleaux.ArcGeometry
import Reuleaux.Taylor
import Reuleaux.Lens
import Reuleaux.Topology
import Reuleaux.Walk
import TauCeti.Analysis.Green.Examples.CurveArea.Jordan
import TauCeti.Analysis.Complex.PlaneSeparation.Convex

/-!
# Green's-Theorem Area Formula for Every Topology and Every Arc Length

Proves Item 8 (Paper Sect. 2.3, Eqs. (2)–(4), L210–244; `core.py:456–505`):
* **Algebraic regrouping** (`cycleGreenSum_eq_segPolySum`): for any closed cycle of circular arcs
  and any basepoint `p`, summing Paper Eq. (2) equals Paper Eq. (4) (circular segments plus
  basepoint-shifted shoelace polygon), uniformly for minor and reflex arcs.
* **Circulation identity** (`signedArea_cycleParam_eq_greenSum`): TauCeti's `signedArea` of the
  piecewise circular-arc boundary parametrisation `C.param` equals `C.greenSum`.
* **Master Green's-theorem area identity** (`area_overlap3_eq_segPolySum`): for every reduced
  non-degenerate three-disc overlap (`V ∈ {2, 3, 4}`: lens, circular triangle, circular
  quadrilateral) and arbitrary arc lengths `Δθ ∈ (0, 2π]` (including reflex arcs `Δθ > π`),
  `area (overlap3 D)` equals Paper Eq. (4) — proved via TauCeti's Jordan Green's theorem
  `AbsolutelyContinuousOnInterval.signedArea_eq_jordanSign_mul_volume_real` and convexity.
* **Complete five-topology area theorem** (`area_overlap3_all_topologies`) covering empty,
  full disc, lens, circular triangle, and circular quadrilateral.
-/

noncomputable section

open MeasureTheory Metric Set Real TauCeti

namespace Reuleaux

/-- Translation invariance of the closed-cycle shoelace sum: shifting all vertices by any
basepoint `p` leaves `∑_i (u_i - p) × (v_i - p)` unchanged. -/
theorem cycle_shoelace_basepoint_invariant {D : Fin 3 → Disk} {n : ℕ}
    (C : BoundaryCycle D n) (p : ℂ) :
    (∑ i : Fin n, cross ((C.arcs i).startPt - p) ((C.arcs i).endPt - p)) =
      ∑ i : Fin n, cross (C.arcs i).startPt (C.arcs i).endPt := by
  let next : Fin n ≃ Fin n :=
    { toFun := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ C.hn⟩
      invFun := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ C.hn⟩
      left_inv := fun i => by
        apply Fin.ext
        dsimp only
        have hi := i.isLt
        by_cases h : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt h, show i.val + 1 + n - 1 = i.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have heq : i.val + 1 = n := by omega
          rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
          omega
      right_inv := fun i => by
        apply Fin.ext
        dsimp only
        have hi := i.isLt
        by_cases h : i.val = 0
        · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
            show n - 1 + 1 = n by omega, Nat.mod_self]
        · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i.val - 1 < n),
            show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi] }
  have htelescope (f : ℂ → ℝ) :
      (∑ i : Fin n, (f (C.arcs i).endPt - f (C.arcs i).startPt)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hsum : (∑ i : Fin n, f (C.arcs i).endPt) = ∑ i : Fin n, f (C.arcs i).startPt := by
      calc (∑ i : Fin n, f (C.arcs i).endPt)
          = ∑ i : Fin n, f (C.arcs (next i)).startPt :=
            Finset.sum_congr rfl fun i _ => congrArg f (C.closed i)
        _ = ∑ i : Fin n, f (C.arcs i).startPt :=
            Equiv.sum_comp next (fun i => f (C.arcs i).startPt)
    linarith
  have hexpand : ∀ i : Fin n,
      cross ((C.arcs i).startPt - p) ((C.arcs i).endPt - p) =
        cross (C.arcs i).startPt (C.arcs i).endPt +
          p.im * ((C.arcs i).endPt.re - (C.arcs i).startPt.re) -
          p.re * ((C.arcs i).endPt.im - (C.arcs i).startPt.im) := by
    intro i
    simp only [cross, Complex.sub_re, Complex.sub_im]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    htelescope Complex.re, htelescope Complex.im]
  ring

private lemma exp_I_mul_eq_mk (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = ⟨Real.cos θ, Real.sin θ⟩ := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]

private lemma boundaryArc_cross_sub_center {D : Fin 3 → Disk} (A : BoundaryArc D) :
    cross (A.startPt - (D A.idx).center) (A.endPt - (D A.idx).center) =
      (D A.idx).radius ^ 2 * Real.sin A.angle := by
  set d := D A.idx
  set u' := A.startPt - d.center
  set v' := A.endPt - d.center
  have hnorm : ‖u'‖ = d.radius := by
    simpa [Disk.circle, Metric.mem_sphere, dist_eq_norm] using A.start_on
  have hv_eq : v' = u' * Complex.exp (Complex.I * (A.angle : ℂ)) := by
    linear_combination A.end_eq
  have hns : star u' * u' = ((d.radius ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
  rw [cross_eq_im_conj_mul, hv_eq, ← mul_assoc, hns, exp_I_mul_eq_mk]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

/-- **Algebraic regrouping from Paper Eq. (2) to Paper Eq. (4)** (Sect. 2.3, L226–232):
for any closed cycle of circular arcs (with arbitrary arc lengths `Δθ ∈ (0, 2π]`, minor or
reflex) and any basepoint `p`,
  `∑_arcs ½ [r_s² Δθ + o_{s,x}(v_y - u_y) - o_{s,y}(v_x - u_x)]`
  `= ∑_arcs r_s²/2 (Δθ - sin Δθ) + ½ ∑_edges (u - p) × (v - p)`. -/
theorem cycleGreenSum_eq_segPolySum {D : Fin 3 → Disk} {n : ℕ}
    (C : BoundaryCycle D n) (p : ℂ) :
    C.greenSum = C.segPolySum p := by
  unfold BoundaryCycle.greenSum BoundaryCycle.segPolySum
  rw [cycle_shoelace_basepoint_invariant C p, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcr := boundaryArc_cross_sub_center (C.arcs i)
  unfold arcGreenTerm segArea
  simp only [cross, Complex.sub_re, Complex.sub_im] at hcr ⊢
  linarith

private lemma cycleParam_eq_eval_of_mem_Icc {D : Fin 3 → Disk} {n : ℕ}
    (C : BoundaryCycle D n) (k : Fin n) {t : ℝ}
    (ht : t ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    C.param t = (C.arcs k).eval (t - (k : ℝ)) := by
  have hk_lt : k.val < n := k.isLt
  have h0 : 0 ≤ t := le_trans (Nat.cast_nonneg k.val) ht.1
  rcases ht.2.lt_or_eq with hlt | heq
  · have htn : t < (n : ℝ) := lt_of_lt_of_le hlt (by exact_mod_cast hk_lt)
    have hfl : Nat.floor t = k.val :=
      (Nat.floor_eq_iff h0).mpr ⟨ht.1, hlt⟩
    unfold BoundaryCycle.param
    rw [dite_eq_left ⟨h0, htn⟩]
    simp only [hfl]
  · have hrhs : (C.arcs k).eval (t - (k : ℝ)) = (C.arcs k).endPt := by
      rw [heq, add_sub_cancel_left]
      simp only [BoundaryArc.eval, one_mul, (C.arcs k).end_eq]
    rw [hrhs]
    by_cases hsucc : k.val + 1 < n
    · have htn : t < (n : ℝ) := by
        rw [heq]; exact_mod_cast hsucc
      have hfl : Nat.floor t = k.val + 1 := by
        rw [heq]
        have : (k.val : ℝ) + 1 = ((k.val + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [this, Nat.floor_natCast]
      unfold BoundaryCycle.param
      rw [dite_eq_left ⟨h0, htn⟩]
      dsimp only
      have hidx : (⟨Nat.floor t, (Nat.floor_lt h0).mpr htn⟩ : Fin n) =
          ⟨k.val + 1, hsucc⟩ := Fin.ext hfl
      rw [hidx, hfl, heq]
      have hsub0 : ((k.val : ℝ) + 1) - (((k.val + 1 : ℕ) : ℝ)) = 0 := by push_cast; ring
      rw [hsub0]
      simp only [BoundaryArc.eval, zero_mul, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one]
      have hcl := C.closed k
      simp only [Nat.mod_eq_of_lt hsucc] at hcl
      rw [hcl]; ring
    · have hkeq : k.val + 1 = n := by omega
      have hnot : ¬ (0 ≤ t ∧ t < (n : ℝ)) := by
        intro h
        have : t = (n : ℝ) := by rw [heq]; exact_mod_cast hkeq
        linarith [h.2]
      unfold BoundaryCycle.param
      rw [dite_eq_right hnot]
      have hcl := C.closed k
      simp only [hkeq, Nat.mod_self] at hcl
      exact hcl.symm

private lemma cycleParam_eventuallyEq_eval {D : Fin 3 → Disk} {n : ℕ}
    (C : BoundaryCycle D n) (k : Fin n) {t : ℝ}
    (ht : t ∈ Ioo (k : ℝ) ((k : ℝ) + 1)) :
    C.param =ᶠ[nhds t] fun s => (C.arcs k).eval (s - (k : ℝ)) := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact cycleParam_eq_eval_of_mem_Icc C k (Ioo_subset_Icc_self hs)

private lemma hasDerivAt_boundaryArc_eval {D : Fin 3 → Disk} (A : BoundaryArc D) (s : ℝ) :
    HasDerivAt A.eval
      (Complex.I * (A.angle : ℂ) * (A.eval s - (D A.idx).center)) s := by
  have h1 : HasDerivAt (fun x : ℝ => (x * A.angle : ℝ)) A.angle s := by
    simpa using (hasDerivAt_id s).mul_const A.angle
  have h2 : HasDerivAt (fun x : ℝ => Complex.I * ((x * A.angle : ℝ) : ℂ))
      (Complex.I * (A.angle : ℂ)) s :=
    h1.ofReal_comp.const_mul Complex.I
  have h3 := (Complex.hasDerivAt_exp _).comp s h2
  have h4 := (h3.const_mul (A.startPt - (D A.idx).center)).const_add (D A.idx).center
  refine h4.congr_deriv ?_
  unfold BoundaryArc.eval
  ring

private lemma hasDerivAt_boundaryArc_eval_sub {D : Fin 3 → Disk} (A : BoundaryArc D)
    (c t : ℝ) :
    HasDerivAt (fun s => A.eval (s - c))
      (Complex.I * (A.angle : ℂ) * (A.eval (t - c) - (D A.idx).center)) t := by
  have hlin : HasDerivAt (fun s : ℝ => s - c) 1 t := by
    simpa only [id_eq] using (hasDerivAt_id t).sub_const c
  have h := (hasDerivAt_boundaryArc_eval A (t - c)).scomp t hlin
  simpa only [Function.comp_def, one_smul] using h

private lemma continuous_boundaryArc_eval_deriv {D : Fin 3 → Disk} (A : BoundaryArc D) :
    Continuous (deriv A.eval) := by
  have heq : deriv A.eval =
      fun s => Complex.I * (A.angle : ℂ) * (A.eval s - (D A.idx).center) :=
    funext fun s => (hasDerivAt_boundaryArc_eval A s).deriv
  rw [heq]
  unfold BoundaryArc.eval
  fun_prop

/-- TauCeti's `signedArea` of the piecewise circular-arc parametrisation `C.param` on `[0, n]`
equals `C.greenSum`. -/
theorem signedArea_cycleParam_eq_greenSum {D : Fin 3 → Disk} {n : ℕ}
    (C : BoundaryCycle D n) :
    TauCeti.signedArea C.param 0 (n : ℝ) = C.greenSum := by
  let f : ℝ → ℝ := fun t =>
    (C.param t).re * (deriv C.param t).im - (C.param t).im * (deriv C.param t).re
  let g : Fin n → ℝ → ℝ := fun k s =>
    ((C.arcs k).eval s).re * (deriv (C.arcs k).eval s).im -
      ((C.arcs k).eval s).im * (deriv (C.arcs k).eval s).re
  have hcont_g (k : Fin n) : Continuous (g k) := by
    have heval : Continuous (C.arcs k).eval := by unfold BoundaryArc.eval; fun_prop
    have hd := continuous_boundaryArc_eval_deriv (C.arcs k)
    exact ((Complex.continuous_re.comp heval).mul (Complex.continuous_im.comp hd)).sub
      ((Complex.continuous_im.comp heval).mul (Complex.continuous_re.comp hd))
  have hae_eq (k : Fin n) :
      ∀ᵐ t ∂volume, t ∈ Set.uIoc (k : ℝ) ((k : ℝ) + 1) → f t = g k (t - (k : ℝ)) := by
    have hne : ∀ᵐ t ∂volume, t ≠ (k : ℝ) + 1 := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)] at hmem
    have hioo : t ∈ Ioo (k : ℝ) ((k : ℝ) + 1) :=
      ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
    have hev := cycleParam_eventuallyEq_eval C k hioo
    have hd_sub := hasDerivAt_boundaryArc_eval_sub (C.arcs k) (k : ℝ) t
    have hd : deriv C.param t = deriv (C.arcs k).eval (t - (k : ℝ)) := by
      rw [hev.deriv_eq, hd_sub.deriv, (hasDerivAt_boundaryArc_eval (C.arcs k) (t - (k : ℝ))).deriv]
    have hpt : C.param t = (C.arcs k).eval (t - (k : ℝ)) := hev.eq_of_nhds
    simp only [f, g, hpt, hd]
  have hint_piece (k : Fin n) : IntervalIntegrable f volume (k : ℝ) ((k : ℝ) + 1) := by
    have hg_int : IntervalIntegrable (fun t => g k (t - (k : ℝ))) volume (k : ℝ) ((k : ℝ) + 1) :=
      ((hcont_g k).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
    refine hg_int.congr_ae ?_
    change ∀ᵐ t ∂volume.restrict (Set.uIoc (k : ℝ) ((k : ℝ) + 1)), g k (t - (k : ℝ)) = f t
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_eq k] with t ht hmem
    exact (ht hmem).symm
  have hpiece (k : Fin n) :
      (∫ t in (k : ℝ)..((k : ℝ) + 1), f t) / 2 =
        arcGreenTerm (D (C.arcs k).idx) (C.arcs k).startPt (C.arcs k).endPt (C.arcs k).angle := by
    rw [intervalIntegral.integral_congr_ae (hae_eq k),
      intervalIntegral.integral_comp_sub_right (g k) (k : ℝ),
      sub_self, add_sub_cancel_left]
    simpa only [g, one_div, div_eq_inv_mul, mul_one] using boundaryArc_eval_signedArea_eq (C.arcs k)
  rw [TauCeti.signedArea_def]
  change (∫ t in (0 : ℝ)..(n : ℝ), f t) / 2 = C.greenSum
  have hsplit : (∫ t in (0 : ℝ)..(n : ℝ), f t) =
      ∑ k : Fin n, ∫ t in (k : ℝ)..((k : ℝ) + 1), f t := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun m : ℕ => (m : ℝ)) (n := n) (f := f) (μ := volume)
      (fun m hm => by simpa only [Nat.cast_add, Nat.cast_one] using hint_piece ⟨m, hm⟩)
    rw [Nat.cast_zero] at hadj
    rw [← hadj, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_add, Nat.cast_one]
  rw [hsplit, Finset.sum_div]
  unfold BoundaryCycle.greenSum
  exact Finset.sum_congr rfl fun k _ => hpiece k

private lemma cycleParam_absolutelyContinuousOnInterval {D : Fin 3 → Disk} {n : ℕ}
    (C : BoundaryCycle D n) :
    AbsolutelyContinuousOnInterval C.param 0 (n : ℝ) := by
  have hpiece (k : Fin n) :
      AbsolutelyContinuousOnInterval C.param (k : ℝ) ((k : ℝ) + 1) := by
    set A := C.arcs k
    let φ : ℝ → ℂ := fun t => A.eval (t - (k : ℝ))
    let K : NNReal := ⟨(D A.idx).radius * A.angle,
      mul_nonneg (D A.idx).radius_pos.le A.angle_pos.le⟩
    have hlip : LipschitzOnWith K φ (Set.uIcc (k : ℝ) ((k : ℝ) + 1)) := by
      rw [Set.uIcc_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)]
      refine (convex_Icc (k : ℝ) ((k : ℝ) + 1)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun t => Complex.I * (A.angle : ℂ) * (A.eval (t - (k : ℝ)) - (D A.idx).center))
        (fun t _ => ?_) (fun t _ => ?_)
      · exact (hasDerivAt_boundaryArc_eval_sub A (k : ℝ) t).hasDerivWithinAt
      · change ‖Complex.I * (A.angle : ℂ) * (A.eval (t - (k : ℝ)) - (D A.idx).center)‖ ≤
          (D A.idx).radius * A.angle
        have hnorm_u : ‖A.startPt - (D A.idx).center‖ = (D A.idx).radius := by
          simpa [Disk.circle, Metric.mem_sphere, dist_eq_norm] using A.start_on
        have hnorm_eval : ‖A.eval (t - (k : ℝ)) - (D A.idx).center‖ = (D A.idx).radius := by
          unfold BoundaryArc.eval
          rw [add_sub_cancel_left, norm_mul, hnorm_u, mul_comm Complex.I,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg A.angle_pos.le, hnorm_eval, mul_comm]
    exact hlip.absolutelyContinuousOnInterval.congr fun t ht => by
      rw [Set.uIcc_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)] at ht
      exact (cycleParam_eq_eval_of_mem_Icc C k ht).symm
  have hind : ∀ m : ℕ, m ≤ n → AbsolutelyContinuousOnInterval C.param 0 (m : ℝ) := by
    intro m hm
    induction m with
    | zero =>
      exact (LipschitzWith.const (C.param 0)).lipschitzOnWith.absolutelyContinuousOnInterval.congr
        fun t ht => by
          rw [Nat.cast_zero, Set.uIcc_self, mem_singleton_iff] at ht
          rw [ht]
    | succ m ih =>
      have hm_lt : m < n := Nat.lt_of_succ_le hm
      have h1 := ih (le_of_lt hm_lt)
      have h2 := hpiece ⟨m, hm_lt⟩
      rw [Nat.cast_add, Nat.cast_one]
      exact h1.trans h2
  exact hind n le_rfl

private lemma boundaryArc_angle_eq_arcAngle_of_ne {D : Fin 3 → Disk} (A : BoundaryArc D)
    (hne : A.startPt ≠ A.endPt) :
    A.angle =
      arcAngle (A.startPt - (D A.idx).center) (A.endPt - (D A.idx).center) := by
  have hu_ne : A.startPt - (D A.idx).center ≠ 0 := by
    intro h
    have hn : ‖A.startPt - (D A.idx).center‖ = (D A.idx).radius := by
      simpa [Disk.circle, Metric.mem_sphere, dist_eq_norm] using A.start_on
    rw [h, norm_zero] at hn
    linarith [(D A.idx).radius_pos]
  have hv_eq : A.endPt - (D A.idx).center =
      (A.startPt - (D A.idx).center) * Complex.exp (Complex.I * (A.angle : ℂ)) := by
    linear_combination A.end_eq
  have _ := hne
  rw [hv_eq, arcAngle_mul_exp hu_ne A.angle_pos A.angle_le]

private lemma area_overlap3_eq_greenSum_of_cycle {D : Fin 3 → Disk}
    (hpos : 0 < vertexCount D) (C : BoundaryCycle D (vertexCount D))
    (hstep : ∀ i : Fin (vertexCount D),
      IsBoundaryArcStep D (C.arcs i).idx (C.arcs i).startPt (C.arcs i).endPt)
    (hparam : C.param '' uIcc 0 (vertexCount D : ℝ) = frontier (overlap3 D))
    (hinj : InjOn C.param (Ico 0 (vertexCount D : ℝ)))
    (hac : AbsolutelyContinuousOnInterval C.param 0 (vertexCount D : ℝ)) :
    area (overlap3 D) = C.greenSum ∧ 0 < area (overlap3 D) := by
  have hV_pos : (0 : ℝ) < (vertexCount D : ℝ) := by exact_mod_cast hpos
  let i0 : Fin (vertexCount D) := ⟨0, hpos⟩
  let A := C.arcs i0
  let s := A.idx
  let u := A.startPt
  let v := A.endPt
  let Δ := A.angle
  have hstep0 : IsBoundaryArcStep D s u v := by simpa only [s, u, v, A] using hstep i0
  obtain ⟨_, _, huv, hu_c, hv_c, _, hmid_in⟩ := hstep0
  have hΔ_eq : Δ = arcAngle (u - (D s).center) (v - (D s).center) :=
    boundaryArc_angle_eq_arcAngle_of_ne A huv
  have ht₀_01 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have ht₀_V : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) (vertexCount D : ℝ) := by
    have hV1 : (1 : ℝ) ≤ (vertexCount D : ℝ) := by exact_mod_cast hpos
    exact ⟨by norm_num, by linarith⟩
  have hev0 : C.param =ᶠ[nhds (1 / 2 : ℝ)] A.eval := by
    have hmem : (1 / 2 : ℝ) ∈ Ioo ((i0 : ℕ) : ℝ) (((i0 : ℕ) : ℝ) + 1) := by
      change (1 / 2 : ℝ) ∈ Ioo ((0 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + 1)
      simpa only [Nat.cast_zero, zero_add] using ht₀_01
    simpa only [i0, A, Nat.cast_zero, sub_zero] using cycleParam_eventuallyEq_eval C i0 hmem
  set m : ℂ := C.param (1 / 2 : ℝ)
  have hm_eq_eval : m = A.eval (1 / 2 : ℝ) := hev0.eq_of_nhds
  have hm_eq_mid : m = arcMidpoint (D s) u v := by
    rw [hm_eq_eval, arcMidpoint_eq_half_angle hu_c hv_c huv]
    unfold BoundaryArc.eval
    rw [show (1 / 2 : ℝ) * Δ = Δ / 2 by ring, hΔ_eq]
  set v₀ : ℂ := Complex.I * (Δ : ℂ) * (m - (D s).center)
  have hd : HasDerivAt C.param v₀ (1 / 2 : ℝ) := by
    have hda := hasDerivAt_boundaryArc_eval A (1 / 2 : ℝ)
    rw [← hm_eq_eval] at hda
    exact hda.congr_of_eventuallyEq hev0
  have hm_norm : ‖m - (D s).center‖ = (D s).radius := by
    rw [hm_eq_eval]
    unfold BoundaryArc.eval
    have hu_norm : ‖u - (D s).center‖ = (D s).radius := by
      simpa [Disk.circle, Metric.mem_sphere, dist_eq_norm] using hu_c
    rw [add_sub_cancel_left, norm_mul, hu_norm, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hm_sub_ne : m - (D s).center ≠ 0 := by
    intro h; rw [h, norm_zero] at hm_norm; linarith [(D s).radius_pos]
  have hv₀_ne : v₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr A.angle_pos.ne'))
      hm_sub_ne
  have hnormal_eq (h : ℝ) :
      m + h • (Complex.I * v₀) =
        (D s).center + ((1 - h * Δ : ℝ) : ℂ) * (m - (D s).center) := by
    simp only [v₀, Complex.real_smul]
    have hI2 : Complex.I * (Complex.I * (Δ : ℂ) * (m - (D s).center)) =
        -(Δ : ℂ) * (m - (D s).center) := by
      calc Complex.I * (Complex.I * (Δ : ℂ) * (m - (D s).center))
          = (Complex.I * Complex.I) * (Δ : ℂ) * (m - (D s).center) := by ring
        _ = (-1) * (Δ : ℂ) * (m - (D s).center) := by rw [Complex.I_mul_I]
        _ = -(Δ : ℂ) * (m - (D s).center) := by ring
    rw [hI2]
    push_cast
    ring
  have hray_s : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), m + h • (Complex.I * v₀) ∈ (D s).openDisk := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos one_pos A.angle_pos)] with h hh
    rw [hnormal_eq, Disk.openDisk, Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left,
      norm_mul, Complex.norm_real, hm_norm]
    have h1 : 0 < 1 - h * Δ := by
      have := (lt_div_iff₀ A.angle_pos).mp hh.2
      linarith
    have h2 : 1 - h * Δ < 1 := by
      linarith [mul_pos hh.1 A.angle_pos]
    rw [Real.norm_of_nonneg h1.le]
    nlinarith [(D s).radius_pos]
  have hray_other (j : Fin 3) (hjs : j ≠ s) :
      ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), m + h • (Complex.I * v₀) ∈ (D j).openDisk := by
    have hcont : Continuous fun h : ℝ => m + h • (Complex.I * v₀) := by fun_prop
    have hm_in_j : m ∈ (D j).openDisk := hm_eq_mid ▸ hmid_in j hjs
    have hnhds : (fun h : ℝ => m + h • (Complex.I * v₀)) ⁻¹' (D j).openDisk ∈ nhds (0 : ℝ) :=
      (isOpen_ball.preimage hcont).mem_nhds (by
        change m + (0 : ℝ) • (Complex.I * v₀) ∈ (D j).openDisk
        simpa using hm_in_j)
    exact nhdsWithin_le_nhds hnhds
  have hray_int : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0),
      m + h • (Complex.I * v₀) ∈ interior (overlap3 D) := by
    have hsub : (D 0).openDisk ∩ (D 1).openDisk ∩ (D 2).openDisk ⊆ interior (overlap3 D) :=
      interior_maximal
        (fun z ⟨⟨h0, h1⟩, h2⟩ => ⟨⟨ball_subset_closedBall h0, ball_subset_closedBall h1⟩,
          ball_subset_closedBall h2⟩)
        ((isOpen_ball.inter isOpen_ball).inter isOpen_ball)
    have hdisk (j : Fin 3) :
        ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), m + h • (Complex.I * v₀) ∈ (D j).openDisk := by
      by_cases hjs : j = s
      · exact hjs ▸ hray_s
      · exact hray_other j hjs
    filter_upwards [hdisk 0, hdisk 1, hdisk 2] with h h0 h1 h2
    exact hsub ⟨⟨h0, h1⟩, h2⟩
  have hne_int : (interior (overlap3 D)).Nonempty := by
    obtain ⟨h, hh⟩ := hray_int.exists
    exact ⟨_, hh⟩
  have hconv := convex_overlap3 D
  have hcomp := isCompact_overlap3 D
  have hinside :
      TauCeti.filledHull (C.param '' uIcc 0 (vertexCount D : ℝ)) \
          (C.param '' uIcc 0 (vertexCount D : ℝ)) =
        interior (overlap3 D) := by
    rw [hparam, hconv.filledHull_frontier_sdiff_frontier hne_int hcomp.isBounded]
  have hclosed : C.param 0 = C.param (vertexCount D : ℝ) := by
    have h0 : C.param 0 = (C.arcs ⟨0, C.hn⟩).startPt := by
      unfold BoundaryCycle.param
      rw [dite_eq_left ⟨le_rfl, hV_pos⟩]
      simp only [Nat.floor_zero, Nat.cast_zero, sub_zero, BoundaryArc.eval, zero_mul,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, add_sub_cancel]
    have hV : C.param (vertexCount D : ℝ) = (C.arcs ⟨0, C.hn⟩).startPt := by
      unfold BoundaryCycle.param
      rw [dite_eq_right (by simp)]
    rw [h0, hV]
  have hjs : TauCeti.Contour.jordanSign C.param 0 (vertexCount D : ℝ) = 1 :=
    (hac.jordanSign_eq_one_iff_eventually_mem_filledHull_sdiff hclosed hinj ht₀_V hd hv₀_ne).mpr
      (hinside.symm ▸ hray_int)
  have harea_eq_signed : TauCeti.signedArea C.param 0 (vertexCount D : ℝ) = area (overlap3 D) := by
    rw [hac.signedArea_eq_jordanSign_mul_volume_real hV_pos hclosed hinj,
      hjs, Int.cast_one, one_mul, hinside]
    change volume.real (interior (overlap3 D)) = volume.real (overlap3 D)
    rw [Measure.real, Measure.real,
      measure_interior_of_null_frontier (hconv.addHaar_frontier volume)]
  have hpos_area : 0 < area (overlap3 D) := by
    rw [area, Measure.real]
    have hm_pos : 0 < volume (interior (overlap3 D)) := isOpen_interior.measure_pos volume hne_int
    have hm_eq : volume (interior (overlap3 D)) = volume (overlap3 D) :=
      measure_interior_of_null_frontier (hconv.addHaar_frontier volume)
    have hm_fin : volume (overlap3 D) ≠ ⊤ :=
      measure_ne_top_of_subset (inter_subset_left.trans inter_subset_left)
        measure_closedBall_lt_top.ne
    exact ENNReal.toReal_pos (hm_eq ▸ hm_pos.ne') hm_fin
  exact ⟨by rw [← harea_eq_signed, signedArea_cycleParam_eq_greenSum], hpos_area⟩

/-- Positivity of the Eq. (4) area sum for the CCW boundary cycle of a reduced overlap:
every circular segment has strictly positive area and the CCW convex vertex polygon has
non-negative shoelace area. -/
theorem cycleSegPolySum_pos_of_boundaryCycle {D : Fin 3 → Disk} (hR : ReducedConfig D)
    (hpos : 0 < vertexCount D) (C : BoundaryCycle D (vertexCount D))
    (hstep : ∀ i : Fin (vertexCount D),
      IsBoundaryArcStep D (C.arcs i).idx (C.arcs i).startPt (C.arcs i).endPt)
    (hparam : C.param '' uIcc 0 (vertexCount D : ℝ) = frontier (overlap3 D))
    (hinj : InjOn C.param (Ico 0 (vertexCount D : ℝ))) (p : ℂ) :
    0 < C.segPolySum p := by
  have _ := hR
  obtain ⟨heq, hgt⟩ := area_overlap3_eq_greenSum_of_cycle hpos C hstep hparam hinj
    (cycleParam_absolutelyContinuousOnInterval C)
  rw [← cycleGreenSum_eq_segPolySum C p, ← heq]
  exact hgt

/-- **Master Green's-Theorem Area Formula (Paper Eq. (4))** for every non-empty reduced topology
(`V = 2` lens, `V = 3` circular triangle, `V = 4` circular quadrilateral) and every arc length
`Δθ ∈ (0, 2π]` (minor and reflex alike):
the Lebesgue area `area (overlap3 D)` equals both `C.greenSum` (Eq. (2) summed) and
`C.segPolySum p` (Eq. (4): circular segments plus basepoint-shifted vertex polygon). -/
theorem area_overlap3_eq_segPolySum {D : Fin 3 → Disk} (hR : ReducedConfig D)
    (hpos : 0 < vertexCount D) (p : ℂ) :
    ∃ C : BoundaryCycle D (vertexCount D),
      (∀ i : Fin (vertexCount D),
        IsBoundaryArcStep D (C.arcs i).idx (C.arcs i).startPt (C.arcs i).endPt ∧
        (C.arcs i).angle =
          arcAngle ((C.arcs i).startPt - (D (C.arcs i).idx).center)
            ((C.arcs i).endPt - (D (C.arcs i).idx).center)) ∧
      area (overlap3 D) = C.segPolySum p ∧
      area (overlap3 D) = C.greenSum := by
  obtain ⟨C, harcs, -, -, hac, -, hinj, hparam⟩ :=
    exists_boundaryCycle_of_reducedConfig hR hpos
  obtain ⟨heq, -⟩ := area_overlap3_eq_greenSum_of_cycle hpos C
    (fun i => (harcs i).1) hparam hinj hac
  exact ⟨C, fun i => ⟨(harcs i).1, (harcs i).2.1⟩,
    heq.trans (cycleGreenSum_eq_segPolySum C p), heq⟩

/-- **Complete five-topology Green's-theorem area summary**:
every non-degenerate three-disc configuration satisfies:
1. Empty: `area (overlap3 D) = 0`;
2. Full disc: `area (overlap3 D) = segArea (D i).radius (2π) = π r_i²`;
3. Two-disc lens: `area (overlap3 D) = lensAreaStable r_i r_j d_ij`;
4. Circular triangle (`V = 3`) or circular quadrilateral (`V = 4`): `area (overlap3 D)` equals
   the Eq. (4) circular-segments-plus-polygon formula along its unique CCW `V`-arc boundary cycle,
   valid uniformly for arcs longer than `π`. -/
theorem area_overlap3_all_topologies (D : Fin 3 → Disk)
    (hnoTan : ∀ i j : Fin 3, i ≠ j →
      dist (D i).center (D j).center ≠ (D i).radius + (D j).radius ∧
      dist (D i).center (D j).center ≠ |(D i).radius - (D j).radius|)
    (hnoTrip : NoTriplePoint D) (p : ℂ) :
    (overlap3 D = ∅ ∧ area (overlap3 D) = 0) ∨
    (∃ i : Fin 3, overlap3 D = (D i).closed ∧
      area (overlap3 D) = segArea (D i).radius (2 * Real.pi)) ∨
    (∃ i j : Fin 3, i ≠ j ∧
      overlap3 D = overlap2 (D i) (D j) ∧
      area (overlap3 D) = lensAreaStable (D i).radius (D j).radius
        (dist (D i).center (D j).center)) ∨
    (ReducedConfig D ∧ (vertexCount D = 3 ∨ vertexCount D = 4) ∧
      ∃ C : BoundaryCycle D (vertexCount D),
        area (overlap3 D) = C.segPolySum p ∧ area (overlap3 D) = C.greenSum) := by
  rcases five_topologies_classification D hnoTan hnoTrip with
    h0 | ⟨i, hi⟩ | ⟨i, j, hij, _, _, hov⟩ | ⟨hR, h3⟩ | ⟨hR, h4⟩
  · left
    exact ⟨h0, by rw [h0, area, measureReal_empty]⟩
  · right; left
    refine ⟨i, hi, ?_⟩
    rw [hi, area_closed, Disk.diskArea, segArea, Real.sin_two_pi]
    ring
  · right; right; left
    exact ⟨i, j, hij, hov, by rw [hov, area_overlap2_eq_lensAreaStable]⟩
  · right; right; right
    obtain ⟨C, -, h1, h2⟩ := area_overlap3_eq_segPolySum hR (by omega) p
    exact ⟨hR, Or.inl h3, C, h1, h2⟩
  · right; right; right
    obtain ⟨C, -, h1, h2⟩ := area_overlap3_eq_segPolySum hR (by omega) p
    exact ⟨hR, Or.inr h4, C, h1, h2⟩

end Reuleaux
