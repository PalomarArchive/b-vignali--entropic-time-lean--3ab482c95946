module

public import Mathlib

/-!
# Thin diamonds (Lemma 11.4), in Minkowski space: the algebra

`T` is a `1`-Lipschitz function on space with `T 0 = 0`; its graph is achronal and passes through the
origin. At every scale `R`, either the graph contains the null segment `{(r, r e) : |r| ≤ R}`, or, up
to a reversal of time, there is a point `q` near the origin such that the part of the past of `q` that
lies above the graph is contained in a thin box. In flat space no small parameter is needed: the
dichotomy holds at each scale. -/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace EntropicTime.Thin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The situation of Lemma 11.4 at the scale `R`, with height `h`: the graph is within `h` of the
future cone at distance `R / 2`, in the direction `e`, and at least `h` above the past cone at the
distance `R`. -/
structure Good (T : E → ℝ) (R h : ℝ) (e : E) : Prop where
  lip : ∀ x y, T x - T y ≤ ‖x - y‖
  zero : T 0 = 0
  norm_e : ‖e‖ = 1
  h_pos : 0 < h
  h_le : h ≤ R
  near : R / 2 - h ≤ T ((R / 2) • e)
  far : ∀ x, ‖x‖ = R → h ≤ R + T x

/-- **Dichotomy at the scale `R`.** -/
theorem dichotomy [FiniteDimensional ℝ E] [Nontrivial E] {T : E → ℝ}
    (hT : ∀ x y, T x - T y ≤ ‖x - y‖) (h0 : T 0 = 0) {R : ℝ} (hR : 0 < R) :
    (∃ e : E, ‖e‖ = 1 ∧ ∀ r, |r| ≤ R → T (r • e) = r) ∨
    (∃ h e, Good T R h e) ∨ ∃ h e, Good (fun x => -T x) R h e := by
  have hc : Continuous T := by
    refine (LipschitzWith.of_le_add (f := T) fun x y => ?_).continuous
    rw [dist_eq_norm]; linarith [hT x y]
  have hK : IsCompact (Metric.sphere (0 : E) R) := isCompact_sphere _ _
  have hne : (Metric.sphere (0 : E) R).Nonempty := NormedSpace.sphere_nonempty.2 hR.le
  obtain ⟨x₁, hx₁, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  obtain ⟨x₂, hx₂, hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
  rw [mem_sphere_zero_iff_norm] at hx₁ hx₂
  have hmin' : ∀ x, ‖x‖ = R → T x₁ ≤ T x := fun x hx =>
    isMinOn_iff.1 hmin x (mem_sphere_zero_iff_norm.2 hx)
  have hmax' : ∀ x, ‖x‖ = R → T x ≤ T x₂ := fun x hx =>
    isMaxOn_iff.1 hmax x (mem_sphere_zero_iff_norm.2 hx)
  have b1 : -R ≤ T x₁ := by have := hT 0 x₁; rw [h0, zero_sub, zero_sub, norm_neg, hx₁] at this; linarith
  have b2 : T x₂ ≤ R := by have := hT x₂ 0; rw [h0, sub_zero, sub_zero, hx₂] at this; linarith
  -- the graph at the distance `R / 2` in the direction of `x`
  have hunit : ∀ x : E, ‖x‖ = R → ‖R⁻¹ • x‖ = 1 ∧ ‖x - (R / 2) • (R⁻¹ • x)‖ = R / 2 := by
    intro x hx
    refine ⟨by rw [norm_smul, hx, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_cancel₀ hR.ne'], ?_⟩
    have : x - (R / 2) • (R⁻¹ • x) = (1 / 2 : ℝ) • x := by
      rw [smul_smul, show R / 2 * R⁻¹ = 1 / 2 by field_simp]; module
    rw [this, norm_smul, hx]; norm_num; ring
  by_cases hseg : T x₁ = -R ∧ T x₂ = R
  · left
    obtain ⟨e1, e2⟩ := hseg
    -- equality in the triangle inequality: `x₁ = -x₂`
    have h3 : ‖x₂ - x₁‖ = ‖x₂‖ + ‖-x₁‖ := by
      refine le_antisymm (by rw [sub_eq_add_neg]; exact norm_add_le _ _) ?_
      have := hT x₂ x₁
      rw [norm_neg, hx₁, hx₂]; linarith
    have h4 : SameRay ℝ x₂ (-x₁) := sameRay_iff_norm_add.2 (by rw [← sub_eq_add_neg]; exact h3)
    have h5 : x₂ = -x₁ := (sameRay_iff_of_norm_eq (by rw [norm_neg, hx₁, hx₂])).1 h4
    refine ⟨R⁻¹ • x₂, (hunit x₂ hx₂).1, fun r hr => ?_⟩
    have n1 := (hunit x₂ hx₂).1
    have e3 : x₂ = R • (R⁻¹ • x₂) := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    set e := R⁻¹ • x₂
    have hr' := abs_le.1 hr
    have h6 := hT x₂ (r • e)
    have h7 := hT (r • e) x₁
    have e4 : x₁ = (-R) • e := by rw [neg_smul, ← e3, h5, neg_neg]
    rw [e3, ← sub_smul, norm_smul, n1, Real.norm_eq_abs, abs_of_nonneg (by linarith), ← e3] at h6
    rw [e4, ← sub_smul, norm_smul, n1, Real.norm_eq_abs, abs_of_nonneg (by linarith), ← e4] at h7
    linarith
  · right
    rcases le_total (R - T x₂) (R + T x₁) with hle | hle
    · left
      have hpos : 0 < R + T x₁ := by
        by_contra h
        exact hseg ⟨by linarith, by linarith⟩
      obtain ⟨n1, n2⟩ := hunit x₂ hx₂
      have h1 := hT x₂ ((R / 2) • (R⁻¹ • x₂))
      rw [n2] at h1
      have h2 := hT 0 ((R / 2) • (R⁻¹ • x₂))
      rw [h0, zero_sub, zero_sub, norm_neg, norm_smul, n1, Real.norm_eq_abs,
        abs_of_pos (by linarith)] at h2
      refine ⟨min (R + T x₁) R, R⁻¹ • x₂, hT, h0, n1, lt_min hpos hR, min_le_right _ _, ?_, fun x hx => ?_⟩
      · rcases le_total (R + T x₁) R with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      · exact (min_le_left _ _).trans (by linarith [hmin' x hx])
    · right
      have hpos : 0 < R - T x₂ := by
        by_contra h
        exact hseg ⟨by linarith, by linarith⟩
      obtain ⟨n1, n2⟩ := hunit x₁ hx₁
      have h1 := hT ((R / 2) • (R⁻¹ • x₁)) x₁
      rw [norm_sub_rev, n2] at h1
      have h2 := hT ((R / 2) • (R⁻¹ • x₁)) 0
      rw [h0, sub_zero, sub_zero, norm_smul, n1, Real.norm_eq_abs, abs_of_pos (by linarith)] at h2
      refine ⟨min (R - T x₂) R, R⁻¹ • x₁, fun x y => ?_, by simp [h0], n1, lt_min hpos hR, min_le_right _ _, ?_,
        fun x hx => ?_⟩
      · have := hT y x; rw [norm_sub_rev] at this; linarith
      · rcases le_total (R - T x₂) R with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      · exact (min_le_left _ _).trans (by linarith [hmax' x hx])

/-- The distance to a point of the axis, in terms of the coordinate `⟪x, e⟫` along the axis. -/
lemma norm_sub_smul_sq {e : E} (he : ‖e‖ = 1) (x : E) (a : ℝ) :
    ‖x - a • e‖ ^ 2 = ‖x‖ ^ 2 - 2 * a * ⟪x, e⟫ + a ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, he, inner_smul_right, Real.norm_eq_abs, mul_one, sq_abs]; ring

section
variable {T : E → ℝ} {R h : ℝ} {e : E} (g : Good T R h e)
include g

/-- No point of the region lies at the distance `R` from the axis of time. -/
lemma Good.not_far {t : ℝ} {x : E} (hx : ‖x‖ = R) (h1 : T x ≤ t)
    (h2 : ‖x - (R / 16) • e‖ ≤ (R + h) / 16 - t) : False := by
  have hR : 0 < R := g.h_pos.trans_le g.h_le
  have hh := g.h_pos
  have hhR := g.h_le
  have a1 : h - R ≤ t := by linarith [g.far x hx]
  have e1 := norm_sub_smul_sq g.norm_e x (R / 16)
  have e2 := norm_sub_smul_sq g.norm_e x (R / 2)
  have a2 : R - R / 16 ≤ ‖x - (R / 16) • e‖ := by
    have := norm_sub_norm_le x ((R / 16) • e)
    rw [hx, norm_smul, g.norm_e, Real.norm_eq_abs, abs_of_pos (by linarith), mul_one] at this
    exact this
  have a3 : t ≤ -(13 / 16) * R := by linarith
  have a4 : R / 2 - h - t ≤ ‖x - (R / 2) • e‖ := by
    have := g.lip ((R / 2) • e) x
    rw [norm_sub_rev] at this
    linarith [g.near]
  have s1 : ‖x - (R / 16) • e‖ ^ 2 ≤ ((R + h) / 16 - t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have s2 : (R / 2 - h - t) ^ 2 ≤ ‖x - (R / 2) • e‖ ^ 2 := pow_le_pow_left₀ (by linarith) a4 2
  rw [e1, hx] at s1
  rw [e2, hx] at s2
  -- eliminate the coordinate along the axis
  have s3 : 7 / 8 * (R ^ 2 - t ^ 2) ≤ 2 / 16 * (1 + 1 / 16) * (R * h) - 6 / 16 * (h * t) := by
    nlinarith [sq_nonneg h]
  have s4 : R * h ≤ R ^ 2 - t ^ 2 := by nlinarith
  have s5 : -(h * t) ≤ h * R := by nlinarith
  nlinarith [mul_pos hR hh]

/-- **The region is thin.** The part above the graph of the past of the point
`q = ((R + h) / 16, (R / 16) e)` is contained in a box of size `R × h × √(R h)`. -/
theorem Good.region_subset {t : ℝ} {x : E} (h1 : T x ≤ t)
    (h2 : ‖x - (R / 16) • e‖ ≤ (R + h) / 16 - t) :
    |t + ⟪x, e⟫| ≤ 3 * R ∧ -(40 * h) ≤ t - ⟪x, e⟫ ∧ t - ⟪x, e⟫ ≤ h ∧
      ‖x - ⟪x, e⟫ • e‖ ^ 2 ≤ 43 ^ 2 * (R * h) := by
  have hR : 0 < R := g.h_pos.trans_le g.h_le
  have hh := g.h_pos
  have hhR := g.h_le
  -- first passage
  have hxR : ‖x‖ < R := by
    by_contra hc
    have hc := not_lt.1 hc
    let c : ℝ → E := fun s => x + s • ((R / 16) • e - x)
    have hcc : Continuous fun s => ‖c s‖ := by fun_prop
    have c0 : ‖c 0‖ = ‖x‖ := by simp [c]
    have c1 : ‖c 1‖ = R / 16 := by
      simp [c, norm_smul, g.norm_e, abs_of_pos hR]
    obtain ⟨s, hs, hsR⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hcc.continuousOn
      (show R ∈ Icc ‖c 1‖ ‖c 0‖ by rw [c0, c1]; exact ⟨by linarith, hc⟩)
    set r := (R + h) / 16 - t with hr
    refine g.not_far (t := t + s * r) hsR ?_ ?_
    · have h3 := g.lip (c s) x
      have h4 : ‖c s - x‖ = s * ‖x - (R / 16) • e‖ := by
        simp only [c, add_sub_cancel_left]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, norm_sub_rev]
      have h5 := mul_le_mul_of_nonneg_left h2 hs.1
      linarith
    · have h4 : c s - (R / 16) • e = (1 - s) • (x - (R / 16) • e) := by simp only [c]; module
      rw [h4, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
      have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - s by linarith [hs.2])
      linarith
  set p := ⟪x, e⟫ with hp
  have hpx : |p| ≤ ‖x‖ := by
    have := abs_real_inner_le_norm x e; rwa [g.norm_e, mul_one] at this
  obtain ⟨p1, p2⟩ := abs_le.1 (hpx.trans hxR.le)
  have e1 := norm_sub_smul_sq g.norm_e x (R / 16)
  have e2 := norm_sub_smul_sq g.norm_e x (R / 2)
  have e3 := norm_sub_smul_sq g.norm_e x p
  rw [← hp] at e1 e2 e3
  set W := ‖x - p • e‖ ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  have s1 : ‖x - (R / 16) • e‖ ^ 2 ≤ ((R + h) / 16 - t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have s1' : W + (p - R / 16) ^ 2 ≤ ((R + h) / 16 - t) ^ 2 := by rw [e1] at s1; rw [e3]; linarith
  have a0 : 0 ≤ (R + h) / 16 - t := (norm_nonneg _).trans h2
  have a1 : R / 16 - p ≤ (R + h) / 16 - t := by
    refine (abs_le_of_sq_le_sq' (?_ : (R / 16 - p) ^ 2 ≤ _) a0).2
    linarith [sq_nonneg (p - R / 16), show (R / 16 - p) ^ 2 = (p - R / 16) ^ 2 by ring]
  have a2 : -R ≤ t := by
    have := g.lip 0 x
    rw [g.zero, zero_sub, zero_sub, norm_neg] at this
    linarith
  have a3 : t ≤ R / 8 := by linarith
  have y1 : -(40 * h) ≤ t - p := by
    by_cases hbig : R ≤ 16 * h
    · linarith
    by_contra hc
    have hbig := not_le.1 hbig
    have hc := not_le.1 hc
    have a4 : R / 2 - h - t ≤ ‖x - (R / 2) • e‖ := by
      have := g.lip ((R / 2) • e) x
      rw [norm_sub_rev] at this
      linarith [g.near]
    have s2 : (R / 2 - h - t) ^ 2 ≤ ‖x - (R / 2) • e‖ ^ 2 := pow_le_pow_left₀ (by linarith) a4 2
    have s2' : (R / 2 - h - t) ^ 2 ≤ W + (p - R / 2) ^ 2 := by rw [e2] at s2; rw [e3]; linarith
    -- with `Y = p - t` the two inequalities give `Y (7R/8 - 17h/16) ≤ C h R`
    have s4 : (p - t) * (7 / 8 * R - 17 / 16 * h) ≤
        h * (17 / 16 * (R / 8 - p - t) + 7 / 8 * R) := by nlinarith [sq_nonneg h]
    have s5 : h * (17 / 16 * (R / 8 - p - t) + 7 / 8 * R) ≤ h * (6 * R) := by gcongr; linarith
    have s6 : 40 * h * (4 / 5 * R) ≤ (p - t) * (7 / 8 * R - 17 / 16 * h) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith [mul_pos hR hh]
  refine ⟨?_, y1, by linarith, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · have s3 : W ≤ ((R + h) / 16 - t - (p - R / 16)) * ((R + h) / 16 - t + (p - R / 16)) := by
      linarith
    have b1 : (R + h) / 16 - t + (p - R / 16) ≤ 41 * h := by linarith
    have b2 : (R + h) / 16 - t - (p - R / 16) ≤ 43 * R := by linarith
    have b3 : 0 ≤ (R + h) / 16 - t + (p - R / 16) := by linarith
    calc W ≤ _ := s3
      _ ≤ 43 * R * (41 * h) := mul_le_mul b2 b1 b3 (by linarith)
      _ ≤ _ := by nlinarith [mul_pos hR hh]

end

/-- A point of coordinates `t + p ∈ [R / 24, R / 12]`, `t - p ∈ [h / 48, h / 24]`, `48 |w| ≤ √(R h)` lies in
the chronological future of the origin and in the past of `q`. -/
lemma small_box_subset {R h : ℝ} (hR : 0 < R) (hh : 0 < h) {e x : E} (he : ‖e‖ = 1) {t : ℝ}
    (h1 : t + ⟪x, e⟫ ∈ Icc (R / 24) (R / 12)) (h2 : t - ⟪x, e⟫ ∈ Icc (h / 48) (h / 24))
    (h3 : ‖x - ⟪x, e⟫ • e‖ ^ 2 ≤ (1 / 48) ^ 2 * (R * h)) :
    ‖x‖ < t ∧ ‖x - (R / 16) • e‖ ≤ (R + h) / 16 - t := by
  have e1 := norm_sub_smul_sq he x (R / 16)
  have e3 := norm_sub_smul_sq he x ⟪x, e⟫
  set p := ⟪x, e⟫
  have hRh := mul_pos hR hh
  obtain ⟨u1, u2⟩ := h1
  obtain ⟨v1, v2⟩ := h2
  constructor
  · refine abs_lt_of_sq_lt_sq (a := ‖x‖) ?_ (by linarith) |>.trans_le' (le_abs_self _)
    have := mul_le_mul u1 v1 (by linarith) (by linarith)
    nlinarith
  · refine (abs_le_of_sq_le_sq (a := ‖x - (R / 16) • e‖) ?_ (by linarith)).trans' (le_abs_self _)
    have := mul_le_mul (show R / 24 ≤ (2 * R + h) / 16 - (t + p) by linarith)
      (show h / 48 ≤ h / 16 - (t - p) by linarith) (by linarith) (by linarith)
    rw [e1]
    nlinarith

end EntropicTime.Thin
