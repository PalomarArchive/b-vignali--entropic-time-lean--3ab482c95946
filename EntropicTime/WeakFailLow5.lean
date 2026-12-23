module

public import Mathlib
public import EntropicTime.WeakFailLow4

/-!
# A density bounded below: the flow
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.WeakFail.Low

/-! ## Estimates for `Φ` -/

lemma Φ_pos {x : ℝ} (h : 0 < x) : 0 < Φ x := by
  have := Φ_strictMonoOn (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h
  rwa [Φ_zero] at this

lemma Φ_le_dΦ {x : ℝ} (h : 0 < x) : Φ x ≤ x * dΦ x ^ 2 := by
  unfold Φ dΦ
  split_ifs with h1
  · have h2 := Real.log_nonpos h.le h1
    have h3 : (3 - Real.log x) ^ 2 ≤ ((3 - Real.log x) * (1 - Real.log x)) ^ 2 := by
      apply pow_le_pow_left₀ (by linarith); nlinarith
    exact mul_le_mul_of_nonneg_left h3 h.le
  · linarith

lemma dΦ_le_rpow {ε : ℝ} (hε : 0 < ε) {x : ℝ} (h : 0 < x) (h1 : x ≤ 1) :
    dΦ x ≤ (3 + 2 / ε) ^ 2 * x ^ (-ε) := by
  have h2 := Real.log_nonpos h.le h1
  have h3 : 3 - Real.log x ≤ (3 + 2 / ε) * Real.exp (ε / 2 * -Real.log x) := by
    have h4 := Real.add_one_le_exp (ε / 2 * -Real.log x)
    have h5 : 1 ≤ Real.exp (ε / 2 * -Real.log x) := Real.one_le_exp (by nlinarith)
    have h6 : -Real.log x = 2 / ε * (ε / 2 * -Real.log x) := by field_simp
    have h7 : 0 < 2 / ε := by positivity
    have h8 : 2 / ε * (ε / 2 * -Real.log x) ≤ 2 / ε * Real.exp (ε / 2 * -Real.log x) := by gcongr; linarith
    linarith
  have h4 : x ^ (-ε) = Real.exp (ε / 2 * -Real.log x) ^ 2 := by
    rw [Real.rpow_def_of_pos h, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h4, ← mul_pow, dΦ, ite_eq_left h1]
  calc (3 - Real.log x) * (1 - Real.log x) ≤ (3 - Real.log x) ^ 2 := by nlinarith
    _ ≤ _ := pow_le_pow_left₀ (by linarith) h3 2

/-- `dΦ x ≤ C x ^ (-ε)` for `0 < x ≤ M`. -/
lemma dΦ_le {ε M : ℝ} (hε : 0 < ε) (hM : 1 ≤ M) {x : ℝ} (h : 0 < x) (h1 : x ≤ M) :
    dΦ x ≤ (3 + 2 / ε) ^ 2 * M ^ ε * x ^ (-ε) := by
  have h2 : 1 ≤ M ^ ε := Real.one_le_rpow hM hε.le
  have h3 : 0 < x ^ (-ε) := Real.rpow_pos_of_pos h _
  have h7 : 0 < 2 / ε := by positivity
  rcases le_total x 1 with h4 | h4
  · refine (dΦ_le_rpow hε h h4).trans ?_
    have : 0 ≤ (3 + 2 / ε) ^ 2 * x ^ (-ε) := by positivity
    nlinarith
  · have h5 : 1 ≤ M ^ ε * x ^ (-ε) := by
      rw [Real.rpow_neg h.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h _), one_mul]
      exact Real.rpow_le_rpow h.le h1 hε.le
    have h6 : dΦ x = 3 := by
      unfold dΦ; split_ifs with h5
      · have : x = 1 := le_antisymm h5 h4
        subst this; norm_num
      · rfl
    rw [h6, mul_assoc]
    nlinarith

lemma dΦ_mul_Φ {x M : ℝ} (hM : 1 ≤ M) (h : 0 < x) (h1 : x ≤ M) :
    dΦ x * Φ x ≤ 256 + 3 * (6 + 3 * M) := by
  rcases le_total x 1 with h4 | h4
  · have h2 := Real.log_nonpos h.le h4
    have h3 : 3 - Real.log x ≤ 4 * Real.exp (-Real.log x / 4) := by
      linarith [Real.add_one_le_exp (-Real.log x / 4)]
    have h5 : (3 - Real.log x) ^ 4 ≤ 256 * x⁻¹ := by
      calc (3 - Real.log x) ^ 4 ≤ (4 * Real.exp (-Real.log x / 4)) ^ 4 := pow_le_pow_left₀ (by linarith) h3 4
        _ = 256 * Real.exp (4 * (-Real.log x / 4)) := by
            rw [mul_pow, ← Real.exp_nat_mul]; norm_num
        _ = 256 * x⁻¹ := by
            rw [show 4 * (-Real.log x / 4) = -Real.log x by ring, Real.exp_neg, Real.exp_log h]
    have h6 : dΦ x * Φ x ≤ x * (3 - Real.log x) ^ 4 := by
      rw [dΦ, ite_eq_left h4, Φ_of_le h4]
      have : (3 - Real.log x) * (1 - Real.log x) ≤ (3 - Real.log x) ^ 2 := by nlinarith
      calc (3 - Real.log x) * (1 - Real.log x) * (x * (3 - Real.log x) ^ 2)
          ≤ (3 - Real.log x) ^ 2 * (x * (3 - Real.log x) ^ 2) := by gcongr
        _ = _ := by ring
    have h7 : x * (3 - Real.log x) ^ 4 ≤ x * (256 * x⁻¹) := by gcongr
    rw [show x * (256 * x⁻¹) = 256 by field_simp] at h7
    linarith
  · have h6 : dΦ x = 3 := by
      unfold dΦ; split_ifs with h5
      · have : x = 1 := le_antisymm h5 h4
        subst this; norm_num
      · rfl
    rw [h6, Φ_of_ge h4]; linarith

/-! ## The time on the bottom -/

/-- The value of `ζ` on the bottom. -/
noncomputable def ζ₀ : ℝ := c₁ * (4 - Real.log 2)

lemma one_le_ζ₀ : 1 ≤ ζ₀ := by
  unfold ζ₀; nlinarith [one_lt_c₁, log_two_bounds.2]

lemma Φ₀_pos : 0 < Φ ζ₀ := Φ_pos (by linarith [one_le_ζ₀])

lemma gg_of_ge {p : ℝ} (h : 2 ≤ p) : gg p = p - Real.log 2 := by
  have h1 : 2 ≤ Real.exp (p - 1) := by
    have := Real.add_one_le_exp (p - 1); linarith
  rw [gg, G_of_ge (by linarith), H_of_ge (by linarith), Real.log_div (Real.exp_pos _).ne' two_ne_zero,
    Real.log_exp]; ring

lemma ζ_face {p b : ℝ} (h : p - b = 4) (h1 : 0 ≤ p + b) (h2 : p + b ≤ 8) : ζ p b = ζ₀ := by
  have hp : 2 ≤ p := by linarith
  have hl := log_two_bounds
  have hg := gg_of_ge hp
  rcases le_total 0 b with h3 | h3
  · have h4 : 1 ≤ Real.exp 3 / 2 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    rw [ζ_eq₁ h3, ζ₁, G_of_ge (by linarith), G_of_ge (by linarith)]
    rw [show Real.exp (-7) / 2 * Real.exp (p - 1) * Real.exp (8 - b - 1) =
      Real.exp (-7) * Real.exp (p - 1) * Real.exp (8 - b - 1) / 2 by ring, ← Real.exp_add,
      ← Real.exp_add, show -7 + (p - 1) + (8 - b - 1) = 3 by linarith, H_of_ge h4,
      Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp, T_of_ge (by linarith), ζ₀]
    ring
  rcases le_total b (-gg p) with h4 | h4
  · have h5 : Real.exp (p - 1) / 2 * Real.exp (-b - 1) = Real.exp (2 - Real.log 2) := by
      rw [Real.exp_sub 2, Real.exp_log two_pos, show Real.exp (p - 1) / 2 * Real.exp (-b - 1) =
        Real.exp (p - 1) * Real.exp (-b - 1) / 2 by ring, ← Real.exp_add]
      congr 2; linarith
    rw [ζ_eq₂ (by linarith) h4, ζ₂, G_of_ge (by linarith), G_of_ge (by linarith), h5, ← Real.exp_half,
      H_of_ge (Real.one_le_exp (by linarith)), Real.log_exp, ζ₀]
    ring
  · rw [ζ_eq₄ (by linarith) h4 h3, ζ₄, hg, T_of_ge (by linarith), ζ₀]; congr 1; linarith

/-! ## The flow -/

lemma ζ_nonneg {p b : ℝ} (hp : 0 ≤ p) (hb : b ≤ 8) : 0 ≤ ζ p b := by
  rcases hb.eq_or_lt with h | h
  · subst h; rw [ζ_eq₁ (by norm_num), ζ₁, sub_self, G_zero, mul_zero, H_zero, T_zero]
  · have := (ζ_mono h).monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hp) hp
    simpa only [ζ_zero] using this

/-- `1 - 2 u` below the front. -/
noncomputable def N (p b : ℝ) : ℝ := Φ (ζ p b) / Φ ζ₀

/-- The constant of the estimates. -/
lemma exists_est : ∃ C, 1 ≤ C ∧ ∀ z ∈ Reg lab, Est C z := by
  obtain ⟨C₁, h1⟩ := est₁
  obtain ⟨C₂, h2⟩ := est₂
  obtain ⟨C₃, h3⟩ := est₃
  obtain ⟨C₄, h4⟩ := est₄
  refine ⟨max 1 (max (max C₁ C₂) (max C₃ C₄)), le_max_left _ _, fun z hz => ?_⟩
  have m1 : C₁ ≤ max 1 (max (max C₁ C₂) (max C₃ C₄)) := by simp
  have m2 : C₂ ≤ max 1 (max (max C₁ C₂) (max C₃ C₄)) := by simp
  have m3 : C₃ ≤ max 1 (max (max C₁ C₂) (max C₃ C₄)) := by simp
  have m4 : C₄ ≤ max 1 (max (max C₁ C₂) (max C₃ C₄)) := by simp
  obtain ⟨hK, n1, n2, n3⟩ := hz
  have n4 : z.2 ≠ -gg z.1 := fun h => n3 (by rw [h, lab_eq₂ hK.1 le_rfl, l₂_border hK.1])
  rcases lt_or_gt_of_ne n1 with h | h
  · rcases lt_or_gt_of_ne n4 with h' | h'
    · exact (h2 z hK h').mono m2 hK
    · rcases lt_or_gt_of_ne n2 with h'' | h''
      · exact (h3 z hK h'' h' h).mono m3 hK
      · exact (h4 z hK h'' h' h).mono m4 hK
  · exact (h1 z hK h).mono m1 hK

/-- The constant of the estimates. -/
noncomputable def C₀ : ℝ := exists_est.choose
lemma one_le_C₀ : 1 ≤ C₀ := exists_est.choose_spec.1
lemma est {z : ℝ × ℝ} (hz : z ∈ Reg lab) : Est C₀ z := exists_est.choose_spec.2 z hz

/-- The density of the trajectories: the Jacobian determinant of (label, time), and `1` where it is not
defined. -/
noncomputable def dens (z : ℝ × ℝ) : ℝ :=
  if 0 < fderiv ℝ (fun z : ℝ × ℝ => lab z.1 z.2) z (1, 0) *
      -(fderiv ℝ (fun z : ℝ × ℝ => N z.1 z.2) z (0, 1)) then
    fderiv ℝ (fun z : ℝ × ℝ => lab z.1 z.2) z (1, 0) *
      -(fderiv ℝ (fun z : ℝ × ℝ => N z.1 z.2) z (0, 1)) else 1

lemma measurable_dens : Measurable dens := by
  have h1 : Measurable fun z : ℝ × ℝ => fderiv ℝ (fun z : ℝ × ℝ => lab z.1 z.2) z (1, 0) *
      -(fderiv ℝ (fun z : ℝ × ℝ => N z.1 z.2) z (0, 1)) :=
    (measurable_fderiv_apply_const ℝ _ _).mul (measurable_fderiv_apply_const ℝ _ _).neg
  exact Measurable.ite (measurableSet_lt measurable_const h1) h1 measurable_const

lemma dens_pos (z : ℝ × ℝ) : 0 < dens z := by
  unfold dens; split_ifs with h
  · exact h
  · exact one_pos

lemma ζ_le {z : ℝ × ℝ} (hz : z ∈ K) : ζ z.1 z.2 ≤ ζ₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  rcases le_total 2 z.1 with hp | hp
  · rw [← ζ_face (p := z.1) (b := z.1 - 4) (by ring) (by linarith) (by linarith)]
    exact (ζ_anti h1).antitoneOn (show z.1 - 4 ≤ 8 by linarith) (show z.2 ≤ 8 by linarith) (by linarith)
  · rw [← ζ_face (p := 2) (b := -2) (by norm_num) (by norm_num) (by norm_num)]
    calc ζ z.1 z.2 ≤ ζ z.1 (-z.1) :=
          (ζ_anti h1).antitoneOn (show -z.1 ≤ 8 by linarith) (show z.2 ≤ 8 by linarith) (by linarith)
      _ ≤ ζ 2 (-z.1) := (ζ_mono (by linarith)).monotoneOn h1.le (by norm_num) hp
      _ ≤ ζ 2 (-2) := (ζ_anti two_pos).antitoneOn (show (-2 : ℝ) ≤ 8 by norm_num)
          (show -z.1 ≤ 8 by linarith) (by linarith)

/-- The derivatives of `N` and of the label at a regular point. -/
lemma deriv_N {z : ℝ × ℝ} (hz : z ∈ Reg lab) : ∃ ζp ζr lp lb : ℝ,
    HasFDerivAt (fun z : ℝ × ℝ => N z.1 z.2) ((dΦ (ζ z.1 z.2) * ζp / Φ ζ₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(dΦ (ζ z.1 z.2) * ζr / Φ ζ₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z ∧
    HasFDerivAt (fun z : ℝ × ℝ => lab z.1 z.2)
      (lp • ContinuousLinearMap.fst ℝ ℝ ℝ + lb • ContinuousLinearMap.snd ℝ ℝ ℝ) z ∧
    0 < ζp ∧ 0 < ζr ∧ 0 < lp ∧ ζp * lb = ζr * lp ∧
    z.1 ^ 2 ≤ C₀ * ζ z.1 z.2 ∧ ζ z.1 z.2 ≤ C₀ * (ζp * ζr) ∧ ζp ≤ C₀ ∧ ζr ≤ C₀ ∧
    1 ≤ C₀ * (dΦ (ζ z.1 z.2) * (lp * ζr)) ∧ lp * ζr * wt z ≤ C₀ ∧
    dens z = lp * (dΦ (ζ z.1 z.2) * ζr / Φ ζ₀) := by
  obtain ⟨ζp, ζr, lp, lb, h1, h2, h3, h4, h5, h⟩ := est hz
  have h0 := ζ_pos hz.1
  have k1 := dΦ_pos h0
  have k2 := Φ₀_pos
  have h6 : HasFDerivAt (fun z : ℝ × ℝ => N z.1 z.2)
      ((dΦ (ζ z.1 z.2) * ζp / Φ ζ₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(dΦ (ζ z.1 z.2) * ζr / Φ ζ₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have h7 : HasFDerivAt (fun z : ℝ × ℝ => Φ (ζ z.1 z.2) * (Φ ζ₀)⁻¹) _ z :=
      (HasDerivAt.comp_hasFDerivAt (h₂ := Φ) z (hasDerivAt_Φ h0) h1).mul_const (Φ ζ₀)⁻¹
    refine h7.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp; ring
  obtain ⟨h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨ζp, ζr, lp, lb, h6, h2, h3, h4, h5, h7, h8, h9, h10, h11, h12.1, h12.2, ?_⟩
  have h13 : fderiv ℝ (fun z : ℝ × ℝ => lab z.1 z.2) z (1, 0) *
      -(fderiv ℝ (fun z : ℝ × ℝ => N z.1 z.2) z (0, 1)) = lp * (dΦ (ζ z.1 z.2) * ζr / Φ ζ₀) := by
    rw [h2.fderiv, h6.fderiv]; simp
  rw [dens, h13, ite_eq_left (by positivity)]

lemma null_reg : volume (K \ Reg lab) = 0 := by
  have hg := continuous_gg
  have h1 : volume {z : ℝ × ℝ | z.2 = 0} = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null (measurableSet_eq_fun measurable_snd
      measurable_const)]
    refine Eventually.of_forall fun x => ?_
    have : Prod.mk x ⁻¹' {w : ℝ × ℝ | w.2 = 0} = {0} := by ext y; simp
    simp only [this]; exact Real.volume_singleton
  have h2 : volume {z : ℝ × ℝ | z.1 = 1} = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null (measurableSet_eq_fun measurable_fst
      measurable_const)]
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hx
    have : Prod.mk x ⁻¹' {w : ℝ × ℝ | w.1 = 1} = ∅ := by ext y; simp [hx]
    simp [this]
  have h3 : volume {z : ℝ × ℝ | z.2 = -gg z.1} = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null (measurableSet_eq_fun measurable_snd
      (by fun_prop))]
    refine Eventually.of_forall fun x => ?_
    have : Prod.mk x ⁻¹' {w : ℝ × ℝ | w.2 = -gg w.1} = {-gg x} := by ext y; simp
    simp only [this]; exact Real.volume_singleton
  refine measure_mono_null ?_ (measure_union_null (measure_union_null h1 h2) h3)
  rintro z ⟨hK, hz⟩
  by_contra hcon
  simp only [mem_union, not_or] at hcon
  exact hz ⟨hK, hcon.1.1, hcon.1.2, fun h => hcon.2 (lab_border hK.1 (by linarith [hK.1, hK.2.2.1]) h)⟩

/-- The bound for `log`. -/
noncomputable def Bd : ℝ := 4 * C₀ * Φ ζ₀ + 4 + C₀ ^ 2 * (256 + 3 * (6 + 3 * ζ₀)) ^ 2 / (4 * Φ ζ₀ ^ 4)

/-- The flow of the second example. -/
noncomputable def flow : Flow where
  N := N
  lab := lab
  N_cont := by
    have h1 : ContinuousOn (fun z : ℝ × ℝ => ζ z.1 z.2) {z | 0 ≤ z.1 ∧ z.2 ≤ 8} :=
      continuousOn_ζ.mono fun z hz => hz.1
    exact (continuousOn_Φ.comp h1 fun z hz => ζ_nonneg hz.1 hz.2).div_const _
  N_zero _ := by rw [N, ζ_zero, Φ_zero, zero_div]
  N_mono {p p' b} h0 h hb := by
    refine div_le_div_of_nonneg_right (Φ_strictMonoOn.monotoneOn (ζ_nonneg h0 hb)
      (ζ_nonneg (h0.trans h) hb) ?_) Φ₀_pos.le
    rcases hb.eq_or_lt with h1 | h1
    · subst h1
      rw [ζ_eq₁ (by norm_num), ζ_eq₁ (by norm_num), ζ₁, ζ₁, sub_self, G_zero, mul_zero, mul_zero]
    · exact (ζ_mono h1).monotoneOn h0 (h0.trans h) h
  N_anti {p b b'} h0 h hb := by
    refine div_le_div_of_nonneg_right (Φ_strictMonoOn.monotoneOn (ζ_nonneg h0 hb)
      (ζ_nonneg h0 (h.trans hb)) ?_) Φ₀_pos.le
    rcases h0.eq_or_lt with h1 | h1
    · subst h1; rw [ζ_zero, ζ_zero]
    · exact (ζ_anti h1).antitoneOn (h.trans hb) hb h
  N_strict {p b b'} h0 h1 h h2 := by
    have hb : b' ≤ 8 := by linarith
    exact div_lt_div_of_pos_right (Φ_strictMonoOn (ζ_nonneg h0.le hb) (ζ_nonneg h0.le (h.le.trans hb))
      (ζ_anti h0 (h.le.trans hb) hb h)) Φ₀_pos
  N_strict' {p p' b} h0 h h1 h2 := by
    have hb : b < 8 := by linarith
    exact div_lt_div_of_pos_right (Φ_strictMonoOn (ζ_nonneg h0.le hb.le) (ζ_nonneg (h0.trans h).le hb.le)
      (ζ_mono hb h0.le (h0.trans h).le h)) Φ₀_pos
  N_face h h1 h2 := by rw [N, ζ_face h h1 h2, div_self Φ₀_pos.ne']
  lab_cont := continuousOn_lab.mono fun z hz => ⟨hz.1, by linarith [hz.1, hz.2.2.2]⟩
  lab_strict {p b b'} h0 _ _ h h2 := lab_mono_b h0 (show b < 8 by linarith) (show b' < 8 by linarith) h
  lab_strict' {p p' b} h0 h _ _ h2 := lab_mono_p (show b < 8 by linarith) h0 (h0.trans h) h
  lab_axis h _ := lab_axis h
  lab_axis' h h' := lab_axis' h (by linarith)
  lab_P h _ _ h' h'' := lab_P h (by linarith) h''
  lab_Q := lab_Q
  dens := dens
  measurable_dens := measurable_dens
  dens_nonneg z := (dens_pos z).le
  dens_pos _ := dens_pos _
  null_reg := null_reg
  B := Bd
  deriv z hz := by
    obtain ⟨ζp, ζr, lp, lb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := deriv_N hz
    have h0 := ζ_pos hz.1
    have h0' := ζ_le hz.1
    have k1 := dΦ_pos h0
    have k2 := Φ₀_pos
    have k3 := one_le_C₀
    have k4 := one_le_ζ₀
    have k5 := Φ_pos h0
    have k6 : Φ (ζ z.1 z.2) ≤ Φ ζ₀ := Φ_strictMonoOn.monotoneOn h0.le (by linarith : (0 : ℝ) ≤ ζ₀) h0'
    refine ⟨_, _, lp, lb, h1, h2, by positivity, by positivity, h5, ?_, h13, ?_, ?_⟩
    · linear_combination dΦ (ζ z.1 z.2) / Φ ζ₀ * h6
    · have l1 := Φ_le_dΦ h0
      have l2 : Real.exp (-Bd) ≤ 1 / (4 * C₀ * Φ ζ₀) := by
        rw [Real.exp_neg, one_div]
        refine inv_anti₀ (by positivity) ?_
        have := Real.add_one_le_exp Bd
        have h14 : 0 ≤ C₀ ^ 2 * (256 + 3 * (6 + 3 * ζ₀)) ^ 2 / (4 * Φ ζ₀ ^ 4) := by positivity
        unfold Bd at this ⊢; linarith
      have l3 : Φ (ζ z.1 z.2) ^ 2 ≤ Φ ζ₀ * (C₀ * (ζp * ζr) * dΦ (ζ z.1 z.2) ^ 2) := by
        calc Φ (ζ z.1 z.2) ^ 2 = Φ (ζ z.1 z.2) * Φ (ζ z.1 z.2) := sq _
          _ ≤ Φ ζ₀ * (ζ z.1 z.2 * dΦ (ζ z.1 z.2) ^ 2) := by gcongr
          _ ≤ _ := by gcongr
      unfold N
      calc Real.exp (-Bd) * (Φ (ζ z.1 z.2) / Φ ζ₀) ^ 2
          ≤ 1 / (4 * C₀ * Φ ζ₀) * (Φ (ζ z.1 z.2) / Φ ζ₀) ^ 2 := by gcongr
        _ = 1 / (4 * C₀ * Φ ζ₀ ^ 3) * Φ (ζ z.1 z.2) ^ 2 := by field_simp
        _ ≤ 1 / (4 * C₀ * Φ ζ₀ ^ 3) * (Φ ζ₀ * (C₀ * (ζp * ζr) * dΦ (ζ z.1 z.2) ^ 2)) := by gcongr
        _ = _ := by field_simp
    · have l1 := dΦ_mul_Φ k4 h0 h0'
      have l2 : C₀ ^ 2 * (256 + 3 * (6 + 3 * ζ₀)) ^ 2 / (4 * Φ ζ₀ ^ 4) ≤ Real.exp Bd := by
        have := Real.add_one_le_exp Bd
        have h14 : 0 ≤ 4 * C₀ * Φ ζ₀ := by positivity
        unfold Bd at this ⊢; linarith
      unfold N
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      refine le_trans ?_ l2
      calc dΦ (ζ z.1 z.2) * ζp / Φ ζ₀ * (dΦ (ζ z.1 z.2) * ζr / Φ ζ₀) / 4 * (Φ (ζ z.1 z.2) / Φ ζ₀) ^ 2
          = ζp * ζr * (dΦ (ζ z.1 z.2) * Φ (ζ z.1 z.2)) ^ 2 / (4 * Φ ζ₀ ^ 4) := by field_simp
        _ ≤ C₀ * C₀ * (256 + 3 * (6 + 3 * ζ₀)) ^ 2 / (4 * Φ ζ₀ ^ 4) := by gcongr
        _ = _ := by rw [sq C₀]

end EntropicTime.WeakFail.Low
