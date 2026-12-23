module

public import Mathlib
public import EntropicTime.WeakFail2

/-!
# The weak Euler-Lagrange equation can fail (Theorem 10.1): properties of the trajectories

* the trajectories below the front carry `dω ds` to a bounded positive density (`lintegral_traj`);
* they solve the characteristic equation of the entropic time (`traj_ode`);
* they are monotone and continuous, go from the bottom to `P` or `Q`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.WeakFail

/-! ## The density -/

/-- Derivative of `Y3` and of `Y1` (with `c = 0` and `c = 8`). -/
noncomputable def dY (c b : ℝ) : ℝ := -(dG (c - b) / G (c - b))

lemma hasDerivAt_Y3 {b : ℝ} (h : b < 0) : HasDerivAt Y3 (dY 0 b) b :=
  hasDerivAt_neg_comp (hasDerivAt_lG (by linarith))
lemma hasDerivAt_Y1 {b : ℝ} (h : b < 8) : HasDerivAt Y1 (dY 8 b) b :=
  hasDerivAt_neg_comp (hasDerivAt_lG (by linarith))

noncomputable def dens1 (z : ℝ × ℝ) : ℝ :=
  |2 * (dHe (5 + (lG z.1 - Y1 z.2)) / 18) *
    (-(H (Real.exp (lG z.1 + Y1 z.2 - 9)) * dHe (lG z.1 + Y1 z.2 - 9)) / 4) * (dG z.1 / G z.1) *
      dY 8 z.2|
noncomputable def dens2 (z : ℝ × ℝ) : ℝ := |2 * (1 / 18) * (-(g z.1 + Y2 z.2) / 4) * dg z.1 * (-1)|
noncomputable def dens3 (z : ℝ × ℝ) : ℝ :=
  |2 * (1 / 3) * (-(Real.exp (lG z.1 + Y3 z.2 - 2)) / 2) * (dG z.1 / G z.1) * dY 0 z.2|

/-- The density of the trajectories in the half-cell below the front, in null coordinates. -/
noncomputable def dens (z : ℝ × ℝ) : ℝ :=
  if 0 < z.2 then dens1 z else if -z.2 < g z.1 then dens2 z else dens3 z

lemma measurable_lG : Measurable lG := Real.measurable_log.comp continuous_G.measurable
lemma measurable_dG : Measurable dG := continuous_dG.measurable
lemma measurable_dHe : Measurable dHe :=
  ((measurable_dG.comp (continuous_H.measurable.comp Real.measurable_exp)).inv).mul
    Real.measurable_exp

lemma measurable_dens : Measurable dens := by
  have h1 := measurable_lG
  have h2 := measurable_dG
  have h3 := measurable_dHe
  have h4 := continuous_G.measurable
  have h5 := continuous_g.measurable
  have h6 := continuous_H.measurable
  have h7 := Real.measurable_exp
  have hY1 : Measurable Y1 := by unfold Y1; fun_prop
  have hY2 : Measurable Y2 := by unfold Y2; fun_prop
  have hY3 : Measurable Y3 := by unfold Y3; fun_prop
  have hdY : ∀ c, Measurable (dY c) := fun c => by unfold dY; fun_prop
  have hdY8 := hdY 8
  have hdY0 := hdY 0
  have hdg : Measurable dg := by unfold dg; fun_prop
  have abs' : ∀ f : ℝ × ℝ → ℝ, Measurable f → Measurable fun z => |f z| := fun f hf =>
    continuous_abs.measurable.comp hf
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_
    (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) ?_ ?_)
  · exact abs' _ (by fun_prop)
  · exact abs' _ (by fun_prop)
  · exact abs' _ (by fun_prop)

/-- The rectangle of labels and times below the front. -/
noncomputable def S : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 (1 / 2)

lemma S_eq : S = S1 ∪ (S2 ∪ S3) := by
  ext ⟨ω, s⟩
  have hq := rt_nonneg s
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    simp only at h1 h2 h3 h4
    rcases le_or_gt ω (2 / 3) with h | h
    · exact Or.inr (Or.inr ⟨⟨h1, h⟩, h3, h4⟩)
    · rcases le_or_gt (18 * ω - 12) (2 * rt s) with h5 | h5
      · exact Or.inr (Or.inl ⟨h, h2, h3, h4, h5⟩)
      · exact Or.inl ⟨h2, h3, h4, h5⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, _⟩ | ⟨⟨h1, h2⟩, h3, h4⟩) <;>
      simp only at h1 h2 h3 h4 <;>
      exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith,
        by simp only; linarith⟩

lemma measurableSet_S1 : MeasurableSet S1 := by
  have h := continuous_rt.measurable
  simp only [S1, ofPred_and]
  repeat' apply MeasurableSet.inter
  all_goals exact measurableSet_lt (by fun_prop) (by fun_prop)
lemma measurableSet_S2 : MeasurableSet S2 := by
  have h := continuous_rt.measurable
  simp only [S2, ofPred_and]
  repeat' apply MeasurableSet.inter
  all_goals first
    | exact measurableSet_lt (by fun_prop) (by fun_prop)
    | exact measurableSet_le (by fun_prop) (by fun_prop)
lemma measurableSet_S3 : MeasurableSet S3 := measurableSet_Ioc.prod measurableSet_Ioo

lemma disjS23 : Disjoint S2 S3 := by
  rw [Set.disjoint_left]; rintro z ⟨h, _⟩ ⟨⟨_, h'⟩, _⟩; linarith
lemma disjS1 : Disjoint S1 (S2 ∪ S3) := by
  rw [Set.disjoint_left]
  rintro z ⟨_, _, _, h⟩ (⟨_, _, _, _, h'⟩ | ⟨⟨_, h'⟩, _⟩)
  · linarith
  · linarith [rt_nonneg z.2]

lemma traj_of_S1 {w : ℝ × ℝ} (h : w ∈ S1) : traj w.1 w.2 = traj1 (18 * w.1 - 12) w.2 := by
  have := rt_nonneg w.2
  rw [traj, ite_eq_right (by linarith [h.2.2.2]), ite_eq_right (by linarith [h.2.2.2])]
lemma traj_of_S2 {w : ℝ × ℝ} (h : w ∈ S2) : traj w.1 w.2 = traj2 (18 * w.1 - 12) w.2 := by
  rw [traj, ite_eq_right (by linarith [h.1]), ite_eq_left (by linarith [h.2.2.2.2])]
lemma traj_of_S3 {w : ℝ × ℝ} (h : w ∈ S3) : traj w.1 w.2 = traj3 w.1 w.2 := by
  rw [traj, ite_eq_left h.1.2]

/-- **The trajectories carry the measure `dω ds` to `dens dp db`.** -/
theorem lintegral_traj (F : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ w in S, F (traj w.1 w.2) = ∫⁻ z in K, ENNReal.ofReal (dens z) * F z := by
  rw [S_eq, K_eq, lintegral_union (measurableSet_S2.union measurableSet_S3) disjS1,
    lintegral_union measurableSet_S3 disjS23,
    lintegral_union (measurableSet_K2.union measurableSet_K3) disj1,
    lintegral_union measurableSet_K3 disj23]
  congr 1
  · rw [setLIntegral_congr_fun measurableSet_S1 fun w hw => by rw [traj_of_S1 hw]]
    rw [lintegral_sector (Λ := fun w => traj1 (18 * w.1 - 12) w.2) (X' := fun p => dG p / G p)
      (Y' := dY 8) (k' := fun v => dHe (5 + v) / 18)
      (f' := fun v => -(H (Real.exp (v - 9)) * dHe (v - 9)) / 4) measurableSet_K1
      (fun z hz => hasDerivAt_lG hz.1) (fun z hz => hasDerivAt_Y1 (by linarith [hz.1, hz.2.2.1]))
      (fun z _ => hasDerivAt_k1 _) (fun z _ => hasDerivAt_f1 _) (fun z hz => sector1_left hz)
      (fun w hw => sector1_right hw)]
    refine setLIntegral_congr_fun measurableSet_K1 fun z hz => ?_
    simp only [dens, ite_eq_left hz.2.1, dens1]
  congr 1
  · rw [setLIntegral_congr_fun measurableSet_S2 fun w hw => by rw [traj_of_S2 hw]]
    rw [lintegral_sector (Λ := fun w => traj2 (18 * w.1 - 12) w.2) (X' := dg)
      (Y' := fun _ => -1) (k' := fun v => 1 / 18)
      (f' := fun v => -v / 4) measurableSet_K2
      (fun z hz => hasDerivAt_g _) (fun z hz => hasDerivAt_Y2 _)
      (fun z _ => hasDerivAt_k2 _) (fun z _ => hasDerivAt_f2 _) (fun z hz => sector2_left hz)
      (fun w hw => sector2_right hw)]
    refine setLIntegral_congr_fun measurableSet_K2 fun z hz => ?_
    simp only [dens, ite_eq_right (not_lt.2 hz.1), ite_eq_left hz.2.1, dens2]
  · rw [setLIntegral_congr_fun measurableSet_S3 fun w hw => by rw [traj_of_S3 hw]]
    rw [lintegral_sector (Λ := fun w => traj3 w.1 w.2) (X' := fun p => dG p / G p)
      (Y' := dY 0) (k' := fun v => 1 / 3)
      (f' := fun v => -(Real.exp (v - 2)) / 2) measurableSet_K3
      (fun z hz => hasDerivAt_lG (by linarith [hz.1, hz.2.1])) (fun z hz => hasDerivAt_Y3 hz.1)
      (fun z _ => hasDerivAt_k3 _) (fun z _ => hasDerivAt_f3 _) (fun z hz => sector3_left hz)
      (fun w hw => sector3_right hw)]
    refine setLIntegral_congr_fun measurableSet_K3 fun z hz => ?_
    simp only [dens, ite_eq_right (not_lt.2 hz.1.le), ite_eq_right (not_lt.2 hz.2.2.1), dens3]

lemma dG_le {p : ℝ} (h : p ≤ 8) : dG p ≤ Real.exp 7 :=
  max_le (Real.one_le_exp (by norm_num)) (by rw [← G_eight]; exact G_strictMono.monotone h)

lemma dHe_le_one (v : ℝ) : dHe v ≤ 1 := by
  rw [dHe, dG_H, inv_mul_le_iff₀ (by positivity), mul_one]; exact le_max_right _ _
lemma dHe_le_exp (v : ℝ) : dHe v ≤ Real.exp v := by
  rw [dHe, dG_H, inv_mul_le_iff₀ (by positivity)]
  nlinarith [le_max_left 1 (Real.exp v), Real.exp_pos v]

lemma hasDerivAt_dg (p : ℝ) : HasDerivAt g (dg p) p := hasDerivAt_g p

lemma dg_pos (p : ℝ) : 0 < dg p :=
  mul_pos (inv_pos.2 (dG_pos _)) (mul_pos (Real.exp_pos _) (dG_pos _))
lemma dg_le (p : ℝ) : dg p ≤ dG p := by
  have h1 := one_le_dG (g p)
  have h2 := dG_pos p
  rw [dg, inv_mul_le_iff₀ (dG_pos _)]
  nlinarith [exp_neg_two_lt_one]
lemma le_dg {p : ℝ} (h : 0 ≤ p) : Real.exp (-2) ≤ dg p := by
  have h1 : dG (g p) ≤ dG p := by
    refine max_le_max le_rfl ?_
    rw [G_g]; nlinarith [exp_neg_two_lt_one, G_nonneg h]
  rw [dg, inv_mul_eq_div, le_div_iff₀ (dG_pos _)]
  exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

lemma exp_add_lG {p r c : ℝ} (hp : 0 < p) (hr : 0 < r) :
    Real.exp (lG p + lG r - c) = Real.exp (-c) * (G p * G r) := by
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, exp_lG hp, exp_lG hr]; ring

/-- In the sector `K1`, `ζ < 2`. -/
lemma K1_lt {z : ℝ × ℝ} (hz : z ∈ K1) : H (Real.exp (lG z.1 + Y1 z.2 - 9)) < 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have e1 := lG_le h1
  have e2 := lG_le (show 0 < 8 - z.2 by linarith)
  have := He_lt (show lG z.1 + Y1 z.2 - 9 < 1 by unfold Y1; linarith)
  rw [H_exp zero_le_one] at this; linarith

lemma dens1_eq {z : ℝ × ℝ} (hz : z ∈ K1) : dens1 z = 2 * (dHe (5 + (lG z.1 - Y1 z.2)) / 18) *
    ((H (Real.exp (lG z.1 + Y1 z.2 - 9)) * dHe (lG z.1 + Y1 z.2 - 9)) / 4) * (dG z.1 / G z.1) *
      (dG (8 - z.2) / G (8 - z.2)) ∧ 0 < dens1 z := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have hr : 0 < 8 - z.2 := by linarith
  have : 0 < 2 * (dHe (5 + (lG z.1 - Y1 z.2)) / 18) *
    ((H (Real.exp (lG z.1 + Y1 z.2 - 9)) * dHe (lG z.1 + Y1 z.2 - 9)) / 4) * (dG z.1 / G z.1) *
      (dG (8 - z.2) / G (8 - z.2)) := by
    have := dHe_pos (5 + (lG z.1 - Y1 z.2))
    have := dHe_pos (lG z.1 + Y1 z.2 - 9)
    have := H_pos (Real.exp_pos (lG z.1 + Y1 z.2 - 9))
    have := G_pos h1
    have := G_pos hr
    have := dG_pos z.1
    have := dG_pos (8 - z.2)
    positivity
  have e : dens1 z = 2 * (dHe (5 + (lG z.1 - Y1 z.2)) / 18) *
    ((H (Real.exp (lG z.1 + Y1 z.2 - 9)) * dHe (lG z.1 + Y1 z.2 - 9)) / 4) * (dG z.1 / G z.1) *
      (dG (8 - z.2) / G (8 - z.2)) := by
    rw [← abs_of_pos this, dens1, dY]; congr 1; ring
  exact ⟨e, e ▸ this⟩

lemma dens2_eq {z : ℝ × ℝ} (hz : z ∈ K2) : dens2 z = (g z.1 - z.2) / 36 * dg z.1 ∧ 0 < dens2 z := by
  have h0 := g_pos (K2_pos hz)
  have : 0 < (g z.1 - z.2) / 36 * dg z.1 := mul_pos (by linarith [hz.1]) (dg_pos _)
  have e : dens2 z = (g z.1 - z.2) / 36 * dg z.1 := by
    rw [← abs_of_pos this, dens2, Y2]; congr 1; ring
  exact ⟨e, e ▸ this⟩

lemma dens3_eq {z : ℝ × ℝ} (hz : z ∈ K3) :
    dens3 z = Real.exp (-2) / 3 * dG z.1 * dG (-z.2) ∧ 0 < dens3 z := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have hp : 0 < z.1 := by linarith
  have hr : 0 < 0 - z.2 := by linarith
  have := G_pos hp
  have := G_pos hr
  have h : 0 < Real.exp (-2) / 3 * dG z.1 * dG (0 - z.2) := by
    have := dG_pos z.1
    have := dG_pos (0 - z.2)
    positivity
  have e : dens3 z = Real.exp (-2) / 3 * dG z.1 * dG (0 - z.2) := by
    rw [← abs_of_pos h, dens3, dY, Y3, exp_add_lG hp hr]
    congr 1; field_simp
  rw [← zero_sub z.2]
  exact ⟨e, e ▸ h⟩

lemma dens_pos {z : ℝ × ℝ} (hz : z ∈ K) : 0 < dens z := by
  rw [K_eq] at hz
  rcases hz with h | h | h
  · rw [dens, ite_eq_left h.2.1]; exact (dens1_eq h).2
  · rw [dens, ite_eq_right (not_lt.2 h.1), ite_eq_left h.2.1]; exact (dens2_eq h).2
  · rw [dens, ite_eq_right (not_lt.2 h.1.le), ite_eq_right (not_lt.2 h.2.2.1)]; exact (dens3_eq h).2

lemma dens_nonneg (z : ℝ × ℝ) : 0 ≤ dens z := by
  unfold dens dens1 dens2 dens3; split_ifs <;> exact abs_nonneg _

lemma dens_le {z : ℝ × ℝ} (hz : z ∈ K) : dens z ≤ Real.exp 14 := by
  have h14 : Real.exp 14 = Real.exp 7 * Real.exp 7 := by rw [← Real.exp_add]; norm_num
  have h7 : 1 ≤ Real.exp 7 := Real.one_le_exp (by norm_num)
  have h70 := Real.exp_pos 7
  rw [K_eq] at hz
  rcases hz with h | h | h
  · rw [dens, ite_eq_left h.2.1, (dens1_eq h).1]
    have hζ := K1_lt h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hr : 0 < 8 - z.2 := by linarith
    have a1 := dHe_le_one (5 + (lG z.1 - Y1 z.2))
    have a3 := dHe_pos (5 + (lG z.1 - Y1 z.2))
    have a4 := dHe_pos (lG z.1 + Y1 z.2 - 9)
    have a5 := H_pos (Real.exp_pos (lG z.1 + Y1 z.2 - 9))
    have g1 := G_pos h1
    have g2 := G_pos hr
    have d1 := dG_le (show z.1 ≤ 8 by linarith)
    have d2 := dG_le (show 8 - z.2 ≤ 8 by linarith)
    have d3 := dG_pos z.1
    have d4 := dG_pos (8 - z.2)
    have a2 : dHe (lG z.1 + Y1 z.2 - 9) ≤ Real.exp (-9) * (G z.1 * G (8 - z.2)) :=
      (dHe_le_exp _).trans_eq (exp_add_lG h1 hr)
    generalize dHe (5 + (lG z.1 - Y1 z.2)) = A at *
    generalize dHe (lG z.1 + Y1 z.2 - 9) = B at *
    generalize H (Real.exp (lG z.1 + Y1 z.2 - 9)) = ζ at *
    have e9 : Real.exp (-9) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    calc 2 * (A / 18) * (ζ * B / 4) * (dG z.1 / G z.1) * (dG (8 - z.2) / G (8 - z.2))
        ≤ 2 * (1 / 18) * (2 * (Real.exp (-9) * (G z.1 * G (8 - z.2))) / 4) * (dG z.1 / G z.1) *
          (dG (8 - z.2) / G (8 - z.2)) := by gcongr
      _ = Real.exp (-9) / 18 * (dG z.1 * dG (8 - z.2)) := by field_simp; norm_num
      _ ≤ 1 * (Real.exp 7 * Real.exp 7) := by gcongr; linarith
      _ = _ := by rw [h14, one_mul]
  · rw [dens, ite_eq_right (not_lt.2 h.1), ite_eq_left h.2.1, (dens2_eq h).1]
    have h1 := K2_lt h
    have h2 := K2_pos h
    have h3 := g_pos h2
    have d1 := dG_le (show z.1 ≤ 8 by linarith [h.1, h.2.2, h.2.1, g_lt h2])
    have d2 := dg_le z.1
    have d3 := dg_pos z.1
    have h4 := h.1
    calc (g z.1 - z.2) / 36 * dg z.1 ≤ 1 * Real.exp 7 := by gcongr; linarith; linarith
      _ ≤ _ := by rw [h14]; nlinarith
  · rw [dens, ite_eq_right (not_lt.2 h.1.le), ite_eq_right (not_lt.2 h.2.2.1), (dens3_eq h).1]
    obtain ⟨h1, h2, h3, h4⟩ := h
    have d1 := dG_le (show z.1 ≤ 8 by linarith)
    have d2 := dG_le (show -z.2 ≤ 8 by linarith)
    have d3 := dG_pos z.1
    have d4 := dG_pos (-z.2)
    calc Real.exp (-2) / 3 * dG z.1 * dG (-z.2) ≤ 1 * Real.exp 7 * Real.exp 7 := by
          gcongr; linarith [exp_neg_two_lt_one]
      _ = _ := by rw [h14, one_mul]

/-! ## The characteristic equation -/

/-- The entropic time below the front. -/
noncomputable def low (z : ℝ × ℝ) : ℝ := (1 - Mfun z.1 z.2) / 2

lemma low_K1 {z : ℝ × ℝ} (hz : z ∈ K1) : low z = f1 (lG z.1 + Y1 z.2) := by
  have h5 := K1_lt hz
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have hr : 0 < 8 - z.2 := by linarith
  have h6 : m1 z.1 z.2 = H (Real.exp (lG z.1 + Y1 z.2 - 9)) ^ 2 / 4 := by
    rw [m1, max_eq_right hr.le, Y1, exp_add_lG h1 hr, mul_assoc]
  have h7 := H_pos (Real.exp_pos (lG z.1 + Y1 z.2 - 9))
  rw [low, Mfun, ite_eq_left h2.le, clip_of_mem h1.le (by linarith), h6, min_eq_right (by nlinarith), f1]

lemma low_K2 {z : ℝ × ℝ} (hz : z ∈ K2) (h0 : z.2 < 0) : low z = f2 (g z.1 + Y2 z.2) := by
  have h5 := K2_lt hz
  have h1 := K2_pos hz
  have h2 := g_pos h1
  have h3 := g_lt h1
  obtain ⟨_, h4, h6⟩ := hz
  have hc : clip z.1 = z.1 := clip_of_mem h1.le (by linarith)
  rw [low, Mfun, ite_eq_right (by linarith), hc, ite_eq_right (by linarith), m2,
    min_eq_right (by nlinarith), f2, Y2]
  ring

lemma low_K3 {z : ℝ × ℝ} (hz : z ∈ K3) : low z = f3 (lG z.1 + Y3 z.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have hp : 0 < z.1 := by linarith
  have hr : 0 < 0 - z.2 := by linarith
  have e1 := lG_le hp
  have e2 := lG_le hr
  have h5 : m3 z.1 z.2 = Real.exp (lG z.1 + Y3 z.2 - 2) := by
    rw [m3, min_eq_right (by linarith), Y3, exp_add_lG hp hr, zero_sub, mul_assoc]
  rw [low, Mfun, ite_eq_right (by linarith), clip_of_mem hp.le (by linarith), ite_eq_left h3, h5,
    min_eq_right (Real.exp_le_one_iff.2 (by unfold Y3; linarith)), f3]

/-- The conclusion of the study of one trajectory at one time. -/
def CharAt (ω s : ℝ) : Prop :=
  ∃ Lp Lb p' b' : ℝ, HasFDerivAt low (Lp • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Lb • ContinuousLinearMap.snd ℝ ℝ ℝ) (traj ω s) ∧
    HasDerivAt (fun r => (traj ω r).1) p' s ∧ HasDerivAt (fun r => (traj ω r).2) b' s ∧
    p' * Lp = 1 / 2 ∧ b' * Lb = 1 / 2 ∧ Lp < 0 ∧ 0 < Lb ∧
    Real.exp (-20) * (1 - 2 * s) ^ 2 ≤ -Lp * Lb ∧ -Lp * Lb ≤ Real.exp 20 ∧ low (traj ω s) = s

lemma charAt_of {X Y k f : ℝ → ℝ} {X' Y' k' f' s ω : ℝ} {γ : ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hX : HasDerivAt X X' (γ s).1)
    (hY : HasDerivAt Y Y' (γ s).2) (hk : HasDerivAt k k' (X (γ s).1 - Y (γ s).2))
    (hf : HasDerivAt f f' (X (γ s).1 + Y (γ s).2)) (hk' : k' ≠ 0) (hX' : 0 < X') (hY' : Y' < 0)
    (hf' : f' < 0)
    (hd : DifferentiableAt ℝ γ s) (hγ : traj ω =ᶠ[𝓝 s] γ)
    (hψ : ∀ᶠ r in 𝓝 s, psi X Y k f (γ r) = (ω, r)) (hU : IsOpen U) (hsU : γ s ∈ U)
    (hlow : ∀ z ∈ U, low z = f (X z.1 + Y z.2))
    (h1 : Real.exp (-20) * (1 - 2 * s) ^ 2 ≤ f' ^ 2 * X' * (-Y'))
    (h2 : f' ^ 2 * X' * (-Y') ≤ Real.exp 20) : CharAt ω s := by
  have hp : HasDerivAt (fun r => (γ r).1) (deriv (fun r => (γ r).1) s) s := hd.fst.hasDerivAt
  have hb : HasDerivAt (fun r => (γ r).2) (deriv (fun r => (γ r).2) s) s := hd.snd.hasDerivAt
  obtain ⟨o1, o2⟩ := sector_ode (p := fun r => (γ r).1) (b := fun r => (γ r).2)
    hX hY hk hf hk' hp hb hψ
  refine ⟨f' * X', f' * Y', _, _, ?_, hp.congr_of_eventuallyEq (hγ.mono fun r hr => by
    simp only [hr]), hb.congr_of_eventuallyEq (hγ.mono fun r hr => by simp only [hr]), o1, o2,
    mul_neg_of_neg_of_pos hf' hX', mul_pos_of_neg_of_neg hf' hY', ?_, ?_, ?_⟩
  · rw [hγ.eq_of_nhds]
    exact (hasFDerivAt_time hX hY hf).congr_of_eventuallyEq
      (mem_of_superset (hU.mem_nhds hsU) hlow)
  · refine h1.trans (le_of_eq (by ring))
  · refine le_trans (le_of_eq (by ring)) h2
  · rw [hγ.eq_of_nhds, hlow _ hsU]
    exact congrArg Prod.snd hψ.self_of_nhds

lemma differentiableAt_H_comp {F : ℝ → ℝ} {s : ℝ} (h : DifferentiableAt ℝ F s) :
    DifferentiableAt ℝ (fun r => H (F r)) s := (hasDerivAt_H _).differentiableAt.comp s h
lemma differentiableAt_G_comp {F : ℝ → ℝ} {s : ℝ} (h : DifferentiableAt ℝ F s) :
    DifferentiableAt ℝ (fun r => G (F r)) s := (hasDerivAt_G _).differentiableAt.comp s h

lemma charAt3 {ω s : ℝ} (hω : 0 < ω) (hω' : ω < 2 / 3) (hs : 0 < s) (hs' : s < 1 / 2) :
    CharAt ω s := by
  have hw : (ω, s) ∈ S3 := ⟨⟨hω, hω'.le⟩, hs, hs'⟩
  obtain ⟨hK, hψ⟩ := sector3_right hw
  simp only at hK hψ
  have hrt := differentiableAt_rt hs'
  have hq := rt_pos hs'
  have hs1 : Real.exp (lG (traj3 ω s).1 + Y3 (traj3 ω s).2 - 2) = 1 - 2 * s := by
    have := congrArg Prod.snd hψ
    simp only [psi, f3] at this; linarith
  have hstr : g (traj3 ω s).1 < -(traj3 ω s).2 := by
    simp only [traj3, neg_neg]
    rw [g, G_H, ← mul_assoc, ← Real.exp_add]
    exact H_strictMono (mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith)) hq)
  have hp : 0 < (traj3 ω s).1 := by linarith [hK.1, hK.2.1]
  have hr : 0 < 0 - (traj3 ω s).2 := by linarith [hK.1]
  have ho : IsOpen {z : ℝ × ℝ | z.2 < 0 ∧ -z.2 < z.1 ∧ g z.1 < -z.2 ∧ z.1 - z.2 < 4} := by
    have hg := continuous_g
    simp only [ofPred_and]
    repeat' apply IsOpen.inter
    all_goals exact isOpen_lt (by fun_prop) (by fun_prop)
  have d1 := dG_pos (traj3 ω s).1
  have d2 := dG_pos (0 - (traj3 ω s).2)
  have g1 := G_pos hp
  have g2 := G_pos hr
  have key : (-(Real.exp (lG (traj3 ω s).1 + Y3 (traj3 ω s).2 - 2)) / 2) ^ 2 *
      (dG (traj3 ω s).1 / G (traj3 ω s).1) * (-dY 0 (traj3 ω s).2) =
      Real.exp (-2) / 4 * (1 - 2 * s) * (dG (traj3 ω s).1 * dG (0 - (traj3 ω s).2)) := by
    rw [div_pow, neg_sq, sq, hs1, ← hs1, Y3, exp_add_lG hp hr, dY]; field_simp; norm_num
  refine charAt_of (hasDerivAt_lG hp) (hasDerivAt_Y3 hK.1) (hasDerivAt_k3 _) (hasDerivAt_f3 _)
    (by norm_num) (by positivity) (by rw [dY]; exact neg_neg_of_pos (by positivity))
    (by linarith [Real.exp_pos (lG (traj3 ω s).1 + Y3 (traj3 ω s).2 - 2)]) ?_ ?_ ?_ ho
    ⟨hK.1, hK.2.1, hstr, hK.2.2.2⟩ (fun z hz => low_K3 ⟨hz.1, hz.2.1, hz.2.2.1.le, hz.2.2.2⟩) ?_ ?_
  · exact (differentiableAt_H_comp (hrt.const_mul _)).prodMk
      (differentiableAt_H_comp (hrt.const_mul _)).neg
  · exact Eventually.of_forall fun r => by rw [traj, ite_eq_left hω'.le]
  · filter_upwards [Ioo_mem_nhds hs hs'] with r hr
    exact (sector3_right (w := (ω, r)) ⟨⟨hω, hω'.le⟩, hr⟩).2
  · rw [key]
    have a1 := one_le_dG (traj3 ω s).1
    have a2 := one_le_dG (0 - (traj3 ω s).2)
    have a3 : Real.exp (-20) ≤ Real.exp (-2) / 4 := by
      have : Real.exp (-2) = Real.exp (-20) * Real.exp 18 := by rw [← Real.exp_add]; norm_num
      rw [this]
      nlinarith [Real.exp_pos (-20), Real.add_one_le_exp 18]
    have a4 : (1 - 2 * s) ^ 2 ≤ 1 - 2 * s := by nlinarith
    calc _ ≤ Real.exp (-2) / 4 * (1 - 2 * s) * 1 := by rw [mul_one]; gcongr
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (by nlinarith) ?_
        exact mul_nonneg (by positivity) (by linarith)
  · rw [key]
    have a1 := dG_le (show (traj3 ω s).1 ≤ 8 by linarith [hK.1, hK.2.2.2])
    have a2 := dG_le (show 0 - (traj3 ω s).2 ≤ 8 by linarith [hK.1, hK.2.2.2])
    calc _ ≤ 1 / 4 * 1 * (Real.exp 7 * Real.exp 7) := by
          have := exp_neg_two_lt_one
          gcongr <;> linarith
      _ ≤ Real.exp 20 := by
        have := Real.exp_le_exp.2 (show (14 : ℝ) ≤ 20 by norm_num)
        have := Real.exp_pos 14
        rw [← Real.exp_add, show (7 : ℝ) + 7 = 14 by norm_num]
        linarith

lemma charAt2 {ω s : ℝ} (hω : 2 / 3 < ω) (hω' : ω < 1) (hs : 0 < s) (hs' : s < 1 / 2)
    (h : 18 * ω - 12 < 2 * rt s) : CharAt ω s := by
  have hw : (ω, s) ∈ S2 := ⟨hω, hω', hs, hs', h.le⟩
  obtain ⟨hK, hψ⟩ := sector2_right hw
  simp only at hK hψ
  have hrt := differentiableAt_rt hs'
  have hq := rt_pos hs'
  set γ := traj2 (18 * ω - 12) with hγ
  have hs1 : (g (γ s).1 + Y2 (γ s).2) ^ 2 / 4 = 1 - 2 * s := by
    have := congrArg Prod.snd hψ
    simp only [psi, f2] at this; linarith
  have hb : (γ s).2 < 0 := by simp only [hγ, traj2]; linarith
  have hp := K2_pos hK
  have hg0 := g_pos hp
  have ho : IsOpen {z : ℝ × ℝ | z.2 < 0 ∧ -z.2 < g z.1 ∧ z.1 - z.2 < 4} := by
    have hg := continuous_g
    simp only [ofPred_and]
    repeat' apply IsOpen.inter
    all_goals exact isOpen_lt (by fun_prop) (by fun_prop)
  have key : (-(g (γ s).1 + Y2 (γ s).2) / 4) ^ 2 * dg (γ s).1 * (-(-1)) =
      1 / 4 * (1 - 2 * s) * dg (γ s).1 := by
    rw [← hs1]; ring
  have hev : ∀ᶠ r in 𝓝 s, 18 * ω - 12 < 2 * rt r :=
    (continuous_const.mul continuous_rt).continuousAt.eventually_const_lt h
  refine charAt_of (hasDerivAt_dg _) (hasDerivAt_Y2 _) (hasDerivAt_k2 _) (hasDerivAt_f2 _)
    (by norm_num) (dg_pos _) (by norm_num)
    (by unfold Y2; linarith) ?_ ?_ ?_ ho
    ⟨hb, hK.2.1, hK.2.2⟩ (fun z hz => low_K2 ⟨hz.1.le, hz.2.1, hz.2.2⟩ hz.1) ?_ ?_
  · refine (differentiableAt_H_comp ((differentiableAt_G_comp ?_).const_mul _)).prodMk ?_
    · exact ((hrt.const_mul 2).add_const _).div_const 2
    · exact ((hrt.const_mul 2).const_sub _).div_const 2
  · filter_upwards [hev] with r hr
    rw [traj, ite_eq_right (by linarith), ite_eq_left hr.le]
  · filter_upwards [Ioo_mem_nhds hs hs', hev] with r hr hr'
    exact (sector2_right (w := (ω, r)) ⟨hω, hω', hr.1, hr.2, hr'.le⟩).2
  · rw [key]
    have a1 := le_dg hp.le
    have a3 : Real.exp (-20) ≤ 1 / 4 * Real.exp (-2) := by
      have : Real.exp (-2) = Real.exp (-20) * Real.exp 18 := by rw [← Real.exp_add]; norm_num
      rw [this]
      nlinarith [Real.exp_pos (-20), Real.add_one_le_exp 18]
    have a4 : (1 - 2 * s) ^ 2 ≤ 1 - 2 * s := by nlinarith
    have a5 : 0 ≤ 1 - 2 * s := by linarith
    calc _ ≤ 1 / 4 * Real.exp (-2) * (1 - 2 * s) := by gcongr
      _ = 1 / 4 * (1 - 2 * s) * Real.exp (-2) := by ring
      _ ≤ _ := by gcongr
  · rw [key]
    have a1 := (dg_le (γ s).1).trans (dG_le (show (γ s).1 ≤ 8 by
      linarith [hK.1, hK.2.2, hK.2.1, g_lt hp]))
    calc _ ≤ 1 / 4 * 1 * Real.exp 7 := by
          have := dg_pos (γ s).1
          gcongr
          linarith
      _ ≤ Real.exp 20 := by
        have := Real.exp_le_exp.2 (show (7 : ℝ) ≤ 20 by norm_num)
        have := Real.exp_pos 7
        linarith

lemma charAt1 {ω s : ℝ} (hω' : ω < 1) (hs : 0 < s) (hs' : s < 1 / 2)
    (h : 2 * rt s < 18 * ω - 12) : CharAt ω s := by
  have hw : (ω, s) ∈ S1 := ⟨hω', hs, hs', h⟩
  obtain ⟨hK, hψ⟩ := sector1_right hw
  simp only at hK hψ
  have hrt := differentiableAt_rt hs'
  have hq := rt_pos hs'
  set γ := traj1 (18 * ω - 12) with hγ
  have hζ2 := K1_lt hK
  have hζ0 := H_pos (Real.exp_pos (lG (γ s).1 + Y1 (γ s).2 - 9))
  set v := lG (γ s).1 + Y1 (γ s).2 - 9 with hv
  have hs1 : H (Real.exp v) ^ 2 / 4 = 1 - 2 * s := by
    have := congrArg Prod.snd hψ
    simp only [psi, f1] at this; linarith
  have hp : 0 < (γ s).1 := hK.1
  have hr : 0 < 8 - (γ s).2 := by linarith [hK.1, hK.2.2.1]
  have ho : IsOpen K1 := by
    simp only [K1, ofPred_and]
    repeat' apply IsOpen.inter
    all_goals exact isOpen_lt (by fun_prop) (by fun_prop)
  have d1 := dG_pos (γ s).1
  have d2 := dG_pos (8 - (γ s).2)
  have g1 := G_pos hp
  have g2 := G_pos hr
  have hdv := dHe_pos v
  have hev : ∀ᶠ r in 𝓝 s, 2 * rt r < 18 * ω - 12 :=
    (continuous_const.mul continuous_rt).continuousAt.eventually_lt_const h
  have ev : Real.exp v = Real.exp (-9) * (G (γ s).1 * G (8 - (γ s).2)) := by
    rw [hv, Y1, exp_add_lG hp hr]
  have key : (-(H (Real.exp v) * dHe v) / 4) ^ 2 * (dG (γ s).1 / G (γ s).1) * (-dY 8 (γ s).2) =
      Real.exp (-9) / 4 * (1 - 2 * s) * (dHe v ^ 2 / Real.exp v) *
        (dG (γ s).1 * dG (8 - (γ s).2)) := by
    rw [← hs1, ev, dY]; field_simp
  have b1 : dHe v ^ 2 / Real.exp v ≤ 1 := by
    rw [div_le_one (Real.exp_pos _), sq]
    exact (mul_le_mul (dHe_le_one v) (dHe_le_exp v) hdv.le zero_le_one).trans_eq (one_mul _)
  have b2 : Real.exp (-2) * (1 - 2 * s) ≤ dHe v ^ 2 / Real.exp v := by
    have c1 : H (Real.exp v) ≤ Real.exp v := by
      have := le_G (H (Real.exp v)); rwa [G_H] at this
    have c2 : dG (H (Real.exp v)) ≤ Real.exp 1 := by
      rw [dG_H]
      refine max_le (Real.one_le_exp zero_le_one) ?_
      have := G_strictMono hζ2
      rw [G_H, G_of_ge (by norm_num)] at this
      norm_num at this; exact Real.exp_le_exp.2 this.le
    have c3 := dG_pos (H (Real.exp v))
    have c4 : dHe v ^ 2 / Real.exp v = Real.exp v / dG (H (Real.exp v)) ^ 2 := by
      rw [dHe]; field_simp
    have c5 : Real.exp (-2) = 1 / Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]; norm_num
    rw [c4, c5, one_div_mul_eq_div]
    have c6 : 1 - 2 * s ≤ Real.exp v := by nlinarith
    have : 0 ≤ 1 - 2 * s := by linarith
    gcongr
  refine charAt_of (hasDerivAt_lG hp) (hasDerivAt_Y1 (by linarith)) (hasDerivAt_k1 _)
    (hasDerivAt_f1 _)
    (by have := dHe_pos (5 + (lG (γ s).1 - Y1 (γ s).2)); positivity) (by positivity)
    (by rw [dY]; exact neg_neg_of_pos (by positivity))
    (by have : 0 < H (Real.exp v) * dHe v := mul_pos hζ0 hdv
        linarith) ?_ ?_ ?_ ho hK (fun z hz => low_K1 hz) ?_ ?_
  · have hG : 0 < G (18 * ω - 12) := G_pos (by linarith)
    have hG2 : 0 < G (2 * rt s) := G_pos (by linarith)
    have hd : DifferentiableAt ℝ (fun r => G (2 * rt r)) s := differentiableAt_G_comp (hrt.const_mul 2)
    refine (differentiableAt_H_comp (DifferentiableAt.const_mul (DifferentiableAt.sqrt
      (hd.mul_const _) (mul_pos hG2 hG).ne') _)).prodMk
      ((differentiableAt_H_comp (DifferentiableAt.const_mul (DifferentiableAt.sqrt
      (hd.div_const _) (div_pos hG2 hG).ne') _)).const_sub 8)
  · filter_upwards [hev] with r hr
    have := rt_nonneg r
    rw [traj, ite_eq_right (by linarith), ite_eq_right (by linarith)]
  · filter_upwards [Ioo_mem_nhds hs hs', hev] with r hr hr'
    exact (sector1_right (w := (ω, r)) ⟨hω', hr.1, hr.2, hr'⟩).2
  · rw [key]
    have a1 := one_le_dG (γ s).1
    have a2 := one_le_dG (8 - (γ s).2)
    have a3 : Real.exp (-20) ≤ Real.exp (-9) / 4 * Real.exp (-2) := by
      have : Real.exp (-9) = Real.exp (-20) * Real.exp 9 * Real.exp 2 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      have h2 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
      have h3 : Real.exp (-9) / 4 * Real.exp (-2) = Real.exp (-20) * (Real.exp 9 / 4) := by
        rw [this]; linear_combination Real.exp (-20) * Real.exp 9 / 4 * h2
      rw [h3]
      nlinarith [Real.exp_pos (-20), Real.add_one_le_exp 9]
    have a5 : 0 ≤ 1 - 2 * s := by linarith
    calc _ ≤ Real.exp (-9) / 4 * Real.exp (-2) * (1 - 2 * s) ^ 2 := by gcongr
      _ = Real.exp (-9) / 4 * (1 - 2 * s) * (Real.exp (-2) * (1 - 2 * s)) * (1 * 1) := by ring
      _ ≤ _ := by gcongr
  · rw [key]
    have a1 := dG_le (show (γ s).1 ≤ 8 by linarith [hK.1, hK.2.1, hK.2.2.1])
    have a2 := dG_le (show 8 - (γ s).2 ≤ 8 by linarith [hK.2.1])
    have a3 : Real.exp (-9) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    have a5 : 1 - 2 * s ≤ 1 := by linarith
    have a6 : 0 ≤ 1 - 2 * s := by linarith
    calc _ ≤ 1 / 4 * 1 * 1 * (Real.exp 7 * Real.exp 7) := by gcongr
      _ ≤ Real.exp 20 := by
        have := Real.exp_le_exp.2 (show (14 : ℝ) ≤ 20 by norm_num)
        have := Real.exp_pos 14
        rw [← Real.exp_add, show (7 : ℝ) + 7 = 14 by norm_num]
        linarith

/-- Along every trajectory, except at the time when it changes sector, the two null coordinates satisfy the
characteristic equation of the entropic time. -/
theorem traj_ode {ω s : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) (h : ω ≠ 2 / 3) (hs : s ∈ Ioo (0 : ℝ) (1 / 2))
    (h' : 18 * ω - 12 ≠ 2 * rt s) : CharAt ω s := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · exact charAt3 hω.1 h1 hs.1 hs.2
  · rcases lt_or_gt_of_ne h' with h2 | h2
    · exact charAt2 h1 hω.2 hs.1 hs.2 h2
    · exact charAt1 hω.2 hs.1 hs.2 h2

end EntropicTime.WeakFail
