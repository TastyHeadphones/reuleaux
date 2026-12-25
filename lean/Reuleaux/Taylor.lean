import Reuleaux.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Remainder Bound for the 9-Term Taylor Series of `θ - sin θ`

Proves Item 9 (Paper Sect. 2.3, L236–239; `core.py:_seg`, L126–136):
* Exact algebraic equivalence between the Horner polynomial `segHorner r δ` in `core.py` (with
  all 9 explicit factorial denominators `3!, 5!, ..., 19!`) and `(r² / 2) * sinDiffTaylor9 δ`.
* General alternating-series / Taylor remainder bounds for `sin θ` on `θ ≥ 0`.
* Exact bound `0 ≤ sinDiffTaylor9 θ - (θ - sin θ) ≤ θ²¹ / 21!` for all `θ ≥ 0`.
* Explicit numerical bounds for `0 < θ < 0.5`:
  - absolute error `|(θ - sin θ) - sinDiffTaylor9 θ| < 10⁻²⁶`,
  - relative error `|(θ - sin θ) - sinDiffTaylor9 θ| / (θ - sin θ) < 10⁻²⁴`
    (more than 8 orders of magnitude below IEEE 754 double-precision unit roundoff `2⁻⁵³`).
-/

noncomputable section

open Real

namespace Reuleaux

private def sinPartial (m : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m,
    (-1 : ℝ) ^ j * θ ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)

private def cosPartial (m : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m,
    (-1 : ℝ) ^ j * θ ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)

private def sinRem (m : ℕ) (θ : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * (Real.sin θ - sinPartial m θ)

private def cosRem (m : ℕ) (θ : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * (Real.cos θ - cosPartial m θ)

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hderiv : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (hf0 : f 0 = 0)
    (hf' : ∀ t, 0 ≤ t → 0 ≤ f' t) :
    ∀ θ, 0 ≤ θ → 0 ≤ f θ := by
  intro θ hθ
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
        exact (hderiv t ht0).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
        rw [(hderiv t ht0).deriv]
        exact hf' t ht0)
  rw [← hf0]
  exact hmono (by simp) hθ hθ

private lemma hasDerivAt_pow_div_fact (k : ℕ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
      (θ ^ k / (Nat.factorial k : ℝ)) θ := by
  have h := (hasDerivAt_pow (k + 1) θ).div_const (Nat.factorial (k + 1) : ℝ)
  convert h using 1
  have hpos : (k + 1 : ℝ) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hpos]

private lemma bounds_step {f g : ℝ → ℝ} {k : ℕ}
    (hderiv : ∀ t, 0 ≤ t → HasDerivAt f (g t) t)
    (hf0 : f 0 = 0)
    (hg : ∀ t, 0 ≤ t → 0 ≤ g t ∧ g t ≤ t ^ k / (Nat.factorial k : ℝ)) :
    ∀ θ, 0 ≤ θ → 0 ≤ f θ ∧ f θ ≤ θ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
  intro θ hθ
  constructor
  · exact nonneg_of_hasDerivAt_nonneg hderiv hf0 (fun t ht => (hg t ht).1) θ hθ
  · have h := nonneg_of_hasDerivAt_nonneg
      (f := fun t => t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) - f t)
      (f' := fun t => t ^ k / (Nat.factorial k : ℝ) - g t)
      (fun t ht => (hasDerivAt_pow_div_fact k t).sub (hderiv t ht))
      (by simp [hf0])
      (fun t ht => sub_nonneg.mpr (hg t ht).2)
      θ hθ
    linarith

private lemma hasDerivAt_sinPartial (m : ℕ) (θ : ℝ) :
    HasDerivAt (sinPartial m) (cosPartial m θ) θ := by
  unfold sinPartial cosPartial
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h := (hasDerivAt_pow_div_fact (2 * j) θ).const_mul ((-1 : ℝ) ^ j)
  convert h using 1
  · ext x
    ring
  · ring

private lemma hasDerivAt_cosPartial_succ (m : ℕ) (θ : ℝ) :
    HasDerivAt (cosPartial (m + 1)) (-sinPartial m θ) θ := by
  unfold cosPartial sinPartial
  have hfun :
      (fun x : ℝ => ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)) =
      (fun x : ℝ => (∑ j ∈ Finset.range m,
        (-1 : ℝ) ^ (j + 1) * x ^ (2 * j + 2) / (Nat.factorial (2 * j + 2) : ℝ)) + 1) := by
    ext x
    rw [Finset.sum_range_succ']
    simp [mul_add]
  rw [hfun]
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ j ∈ Finset.range m,
        (-1 : ℝ) ^ (j + 1) * x ^ (2 * j + 2) / (Nat.factorial (2 * j + 2) : ℝ))
      (-∑ j ∈ Finset.range m,
        (-1 : ℝ) ^ j * θ ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) θ := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h := (hasDerivAt_pow_div_fact (2 * j + 1) θ).const_mul ((-1 : ℝ) ^ (j + 1))
    convert h using 1
    · ext x
      ring
    · rw [pow_succ]
      ring
  simpa using hsum.add_const (1 : ℝ)

private lemma hasDerivAt_sinRem (m : ℕ) (θ : ℝ) :
    HasDerivAt (sinRem m) (cosRem m θ) θ := by
  unfold sinRem cosRem
  exact ((Real.hasDerivAt_sin θ).sub (hasDerivAt_sinPartial m θ)).const_mul ((-1 : ℝ) ^ m)

private lemma hasDerivAt_cosRem_succ (m : ℕ) (θ : ℝ) :
    HasDerivAt (cosRem (m + 1)) (sinRem m θ) θ := by
  unfold cosRem sinRem
  have h := ((Real.hasDerivAt_cos θ).sub (hasDerivAt_cosPartial_succ m θ)).const_mul
    ((-1 : ℝ) ^ (m + 1))
  convert h using 1
  rw [pow_succ]
  ring

private lemma sinRem_zero (m : ℕ) : sinRem m 0 = 0 := by
  unfold sinRem sinPartial
  simp

private lemma cosRem_succ_zero (m : ℕ) : cosRem (m + 1) 0 = 0 := by
  unfold cosRem cosPartial
  rw [Finset.sum_range_succ']
  simp

private lemma sinRem_bounds_aux :
    ∀ k : ℕ, ∀ θ : ℝ, 0 ≤ θ →
      0 ≤ sinRem (k + 1) θ ∧
        sinRem (k + 1) θ ≤ θ ^ (2 * (k + 1) + 1) / (Nat.factorial (2 * (k + 1) + 1) : ℝ)
  | 0 => by
    have hcos_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ cosRem 1 t := by
      intro t _
      unfold cosRem cosPartial
      simp only [pow_one, Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      linarith [Real.cos_le_one t]
    have hsin_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ sinRem 1 t :=
      nonneg_of_hasDerivAt_nonneg (fun t _ => hasDerivAt_sinRem 1 t) (sinRem_zero 1) hcos_nn
    have hcos_le : ∀ t : ℝ, 0 ≤ t →
        0 ≤ cosRem 1 t ∧ cosRem 1 t ≤ t ^ 2 / (Nat.factorial 2 : ℝ) := by
      intro t ht
      refine ⟨hcos_nn t ht, ?_⟩
      have h := nonneg_of_hasDerivAt_nonneg
        (f := fun x => x ^ 2 / (Nat.factorial 2 : ℝ) - cosRem 1 x)
        (f' := fun x => x ^ 1 / (Nat.factorial 1 : ℝ) - sinRem 0 x)
        (fun x _ => (hasDerivAt_pow_div_fact 1 x).sub (hasDerivAt_cosRem_succ 0 x))
        (by simp [cosRem_succ_zero 0])
        (fun x hx => by
          have hs := hsin_nn x hx
          unfold sinRem sinPartial at hs ⊢
          simp at hs ⊢
          linarith)
        t ht
      linarith
    intro θ hθ
    exact bounds_step (k := 2) (fun t _ => hasDerivAt_sinRem 1 t) (sinRem_zero 1) hcos_le θ hθ
  | k + 1 => by
    have hprev := sinRem_bounds_aux k
    have hcos := bounds_step (k := 2 * (k + 1) + 1)
      (fun t _ => hasDerivAt_cosRem_succ (k + 1) t) (cosRem_succ_zero (k + 1)) hprev
    have hsin := bounds_step (k := 2 * (k + 1) + 2)
      (fun t _ => hasDerivAt_sinRem (k + 2) t) (sinRem_zero (k + 2)) hcos
    intro θ hθ
    simpa [Nat.mul_add, Nat.add_assoc] using hsin θ hθ

/-- The Horner evaluation `_seg(r, δ)` in `core.py:130–135` equals
`(r² / 2) * ∑_{n=1}^{9} (-1)^{n+1} δ^{2n+1} / (2n+1)!`. -/
theorem segHorner_eq_mul_sinDiffTaylor9 (r δ : ℝ) :
    segHorner r δ = r ^ 2 / 2 * sinDiffTaylor9 δ := by
  have hIcc : Finset.Icc (1 : ℕ) 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  unfold segHorner sinDiffTaylor9
  rw [hIcc]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Nat.factorial]
  ring

/-- General alternating-series sign and magnitude bound for the Maclaurin partial sums of `sin`
on `θ ≥ 0` for `m ≥ 1`:
`0 ≤ (-1)^m * (sin θ - ∑_{j=0}^{m-1} (-1)^j θ^{2j+1} / (2j+1)!) ≤ θ^{2m+1} / (2m+1)!`.

Note: `m = 0` (`0 ≤ sin θ ≤ θ`) does not hold for arbitrary `θ ≥ 0` (e.g., `θ = 4`), so `hm`
requires `1 ≤ m`. -/
theorem sin_taylor_alternating_bound (m : ℕ) (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 ≤ θ) :
    let S := ∑ j ∈ Finset.range m,
      (-1 : ℝ) ^ j * θ ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)
    0 ≤ (-1 : ℝ) ^ m * (Real.sin θ - S) ∧
      (-1 : ℝ) ^ m * (Real.sin θ - S) ≤ θ ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact sinRem_bounds_aux k θ hθ

/-- **Exact 9-term Taylor remainder bound for `θ - sin θ`** (Paper Sect. 2.3, L236–239):
for all `θ ≥ 0`, `sinDiffTaylor9 θ` overestimates `θ - sin θ` by at most `θ²¹ / 21!`. -/
theorem sinDiffTaylor9_sub_bounds {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ sinDiffTaylor9 θ - (θ - Real.sin θ) ∧
      sinDiffTaylor9 θ - (θ - Real.sin θ) ≤ θ ^ 21 / (Nat.factorial 21 : ℝ) := by
  have hb := sin_taylor_alternating_bound 10 (by omega) hθ
  have hS : ∑ j ∈ Finset.range 10,
      (-1 : ℝ) ^ j * θ ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ) =
      θ - sinDiffTaylor9 θ := by
    unfold sinDiffTaylor9
    rw [Finset.sum_range_succ']
    have hIcc : Finset.Icc (1 : ℕ) 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
    have hrange : Finset.range 9 = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
    rw [hIcc, hrange]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Nat.factorial]
    ring
  simp only [hS] at hb
  have heq : (-1 : ℝ) ^ 10 * (Real.sin θ - (θ - sinDiffTaylor9 θ)) =
      sinDiffTaylor9 θ - (θ - Real.sin θ) := by ring
  rw [heq] at hb
  exact hb

/-- Absolute error bound for `0 ≤ θ ≤ 1/2`: `|(θ - sin θ) - sinDiffTaylor9 θ| ≤ (1/2)²¹ / 21!`. -/
theorem sinDiffTaylor9_abs_err_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    |(θ - Real.sin θ) - sinDiffTaylor9 θ| ≤ (1 / 2 : ℝ) ^ 21 / (Nat.factorial 21 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := sinDiffTaylor9_sub_bounds hθ0
  rw [abs_sub_comm, abs_of_nonneg hlo]
  refine hhi.trans ?_
  have hpow : θ ^ 21 ≤ (1 / 2 : ℝ) ^ 21 := pow_le_pow_left₀ hθ0 hθ1 21
  exact div_le_div_of_nonneg_right hpow (by positivity)

/-- Explicit decimal absolute error bound for `0 ≤ θ < 0.5`:
`< 10⁻²⁶` (exact value `≈ 9.34 × 10⁻²⁷`). -/
theorem sinDiffTaylor9_abs_err_lt {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) :
    |(θ - Real.sin θ) - sinDiffTaylor9 θ| < (10 : ℝ) ^ (-26 : ℤ) := by
  calc |(θ - Real.sin θ) - sinDiffTaylor9 θ|
      ≤ (1 / 2 : ℝ) ^ 21 / (Nat.factorial 21 : ℝ) :=
        sinDiffTaylor9_abs_err_le hθ0 (le_of_lt hθ1)
    _ < (10 : ℝ) ^ (-26 : ℤ) := by norm_num [Nat.factorial]

/-- Cubic lower bound on `θ - sin θ` for `0 ≤ θ ≤ 1/2`: `(79 / 480) θ³ ≤ θ - sin θ`. -/
theorem sinDiff_ge_cubic {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    (79 / 480 : ℝ) * θ ^ 3 ≤ θ - Real.sin θ := by
  have hb := (sin_taylor_alternating_bound 2 (by omega) hθ0).2
  have hS : ∑ j ∈ Finset.range 2,
      (-1 : ℝ) ^ j * θ ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ) =
      θ - θ ^ 3 / 6 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [hS] at hb
  have hθ2 : θ ^ 2 ≤ 1 / 4 := by nlinarith
  have hθ3 : 0 ≤ θ ^ 3 := pow_nonneg hθ0 3
  have hrem : θ ^ 5 / (Nat.factorial 5 : ℝ) = θ ^ 3 * (θ ^ 2 / 120) := by
    norm_num [Nat.factorial]
    ring
  rw [hrem] at hb
  have hle : θ ^ 3 * (θ ^ 2 / 120) ≤ θ ^ 3 * (1 / 480) := by
    nlinarith
  nlinarith

/-- Strict positivity of `θ - sin θ` for `0 < θ`. -/
theorem sinDiff_pos {θ : ℝ} (hθ : 0 < θ) : 0 < θ - Real.sin θ := by
  by_cases h1 : θ ≤ 1
  · have hb := (sin_taylor_alternating_bound 2 (by omega) (le_of_lt hθ)).2
    have hS : ∑ j ∈ Finset.range 2,
        (-1 : ℝ) ^ j * θ ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ) =
        θ - θ ^ 3 / 6 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
      ring
    rw [hS] at hb
    have hθ2 : θ ^ 2 ≤ 1 := by nlinarith
    have hθ3 : 0 < θ ^ 3 := by positivity
    have hrem : θ ^ 5 / (Nat.factorial 5 : ℝ) = θ ^ 3 * (θ ^ 2 / 120) := by
      norm_num [Nat.factorial]
      ring
    rw [hrem] at hb
    nlinarith
  · linarith [Real.sin_le_one θ]

/-- **Relative error bound for the 9-term Taylor series** when `0 < θ < 0.5`:
`|(θ - sin θ) - sinDiffTaylor9 θ| / (θ - sin θ) < 10⁻²⁴` (far below `2⁻⁵³`). -/
theorem sinDiffTaylor9_rel_err_lt {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    |(θ - Real.sin θ) - sinDiffTaylor9 θ| / (θ - Real.sin θ) < (10 : ℝ) ^ (-24 : ℤ) := by
  obtain ⟨hlo, hhi⟩ := sinDiffTaylor9_sub_bounds (le_of_lt hθ0)
  have hden_ge : (79 / 480 : ℝ) * θ ^ 3 ≤ θ - Real.sin θ :=
    sinDiff_ge_cubic (le_of_lt hθ0) (le_of_lt hθ1)
  have hden_pos : 0 < (79 / 480 : ℝ) * θ ^ 3 := by positivity
  rw [abs_sub_comm, abs_of_nonneg hlo]
  calc (sinDiffTaylor9 θ - (θ - Real.sin θ)) / (θ - Real.sin θ)
      ≤ (θ ^ 21 / (Nat.factorial 21 : ℝ)) / ((79 / 480 : ℝ) * θ ^ 3) := by
        exact div_le_div₀ (by positivity) hhi hden_pos hden_ge
    _ = θ ^ 18 * (480 / (79 * (Nat.factorial 21 : ℝ))) := by
        have hne : θ ≠ 0 := ne_of_gt hθ0
        field_simp [hne]
    _ ≤ (1 / 2 : ℝ) ^ 18 * (480 / (79 * (Nat.factorial 21 : ℝ))) := by
        gcongr
    _ < (10 : ℝ) ^ (-24 : ℤ) := by norm_num [Nat.factorial]

/-- **Relative error of `_seg(r, δ)` in `core.py`** for `r > 0` and `0 < δ < 0.5`:
`|segArea r δ - segHorner r δ| / segArea r δ < 10⁻²⁴`. -/
theorem segHorner_rel_err_lt {r δ : ℝ} (hr : 0 < r) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    |segArea r δ - segHorner r δ| / segArea r δ < (10 : ℝ) ^ (-24 : ℤ) := by
  have hpos : 0 < r ^ 2 / 2 := by positivity
  have heq : |segArea r δ - segHorner r δ| / segArea r δ =
      |(δ - Real.sin δ) - sinDiffTaylor9 δ| / (δ - Real.sin δ) := by
    rw [segArea, segHorner_eq_mul_sinDiffTaylor9, ← mul_sub, abs_mul, abs_of_pos hpos,
      mul_div_mul_left _ _ (ne_of_gt hpos)]
  rw [heq]
  exact sinDiffTaylor9_rel_err_lt hδ0 hδ1

end Reuleaux
