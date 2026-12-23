module

public import Mathlib
public import EntropicTime.WeakFail5

/-!
# The weak Euler-Lagrange equation can fail (Theorem 10.1): the theorem
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime.WeakFail

/-! ## `ρ` is foliated by the trajectories of `A (du)` -/

lemma arc_face (h : Bool) {ω : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) :
    arc false h ω 0 0 = 0 ∧ arc true h ω 1 0 = 1 := by
  have h1 := traj_zero hω.1 hω.2
  have h2 := traj_zero (ω := 1 - ω) (by linarith [hω.2]) (by linarith [hω.1])
  rw [arc_false, arc_true, sub_self]
  constructor <;> cases h <;> simp [Cell.pt, cell] <;> linarith

lemma pt_values : (cell false false).pt (0, 0) = ![1 / 4, 0] ∧
    (cell false false).pt (0, 8) = ![3 / 4, 1 / 2] ∧ (cell false true).pt (0, 0) = ![1 / 4, 1] ∧
    (cell false true).pt (0, 8) = ![3 / 4, 1 / 2] ∧ (cell true false).pt (0, 0) = ![3 / 4, 1 / 2] ∧
    (cell true false).pt (0, 8) = ![1 / 4, 0] ∧ (cell true true).pt (0, 0) = ![3 / 4, 1 / 2] ∧
    (cell true true).pt (0, 8) = ![1 / 4, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Cell.pt, cell] <;> norm_num

lemma pt_half (j h : Bool) (ω : ℝ) :
    (cell j h).pt (traj ω (1 / 2)) 0 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := pt_values
  rw [traj_half]
  split_ifs <;> cases j <;> cases h <;> simp only [h1, h2, h3, h4, h5, h6, h7, h8] <;>
    simp <;> norm_num

lemma pt_interior (j h : Bool) {ω s : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    (cell j h).pt (traj ω s) 0 ∈ Ioo (0 : ℝ) 1 := by
  rcases hs'.eq_or_lt with h1 | h1
  · rw [h1]; exact pt_half j h ω
  · refine (u_cell j h (z := (cell j h).pt (traj ω s)) ?_).1
    rw [Cell.toNull_pt]; exact traj_mem_K ⟨hω, hs, h1⟩

lemma one_sub_mem {ω : ℝ} (h : ω ∈ Ioo (0 : ℝ) 1) : 1 - ω ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [h.2], by linarith [h.1]⟩

lemma Γ_interior {ω : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) (h : Bool) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Γ ((ω, h), s) 0 ∈ Ioo (0 : ℝ) 1 := by
  unfold Γ
  split_ifs with h1
  · simp only [arc_false]; exact pt_interior false h hω hs.1 h1
  · simp only [arc_true]
    exact pt_interior true h (one_sub_mem hω) (by linarith [hs.2]) (by linarith [not_le.1 h1])

lemma Γ_causal (ω : ℝ) (h : Bool) {s s' : ℝ} (hs : s ≤ s') :
    CausalLE (d := 1) (Γ ((ω, h), s)) (Γ ((ω, h), s')) := by
  rw [causalLE_iff]
  unfold Γ
  simp only
  split_ifs with h1 h2 h2
  · obtain ⟨m1, m2⟩ := traj_mono ω hs
    simp only [arc_false]
    cases h <;> simp [Cell.pt, cell] <;> rw [abs_le] <;> constructor <;> linarith
  · linarith
  · -- across the front
    obtain ⟨b1, b2, b3⟩ := traj_bounds (ω := ω) h2
    obtain ⟨c1, c2, c3⟩ := traj_bounds (ω := 1 - ω) (s := 1 - s') (by linarith [not_le.1 h1])
    have hsum : (traj ω s).2 + (traj (1 - ω) (1 - s')).2 ≤ 8 := by
      rcases le_total ω (2 / 3) with h3 | h3
      · linarith [b3 h3]
      · linarith [c3 (by linarith)]
    simp only [arc_false, arc_true]
    cases h <;> simp [Cell.pt, cell] <;> rw [abs_le] <;> constructor <;> linarith
  · obtain ⟨m1, m2⟩ := traj_mono (1 - ω) (show 1 - s' ≤ 1 - s by linarith)
    simp only [arc_true]
    cases h <;> simp [Cell.pt, cell] <;> rw [abs_le] <;> constructor <;> linarith

/-- The exceptional times of a trajectory: the changes of sector and the passage of the front. -/
noncomputable def bad (ω : ℝ) : Set ℝ :=
  {1 / 2, (1 - (9 * ω - 6) ^ 2) / 2, 1 - (1 - (9 * (1 - ω) - 6) ^ 2) / 2}

lemma countable_bad (ω : ℝ) : (bad ω).Countable := by
  unfold bad; exact (Set.toFinite _).countable

/-- The properties of the foliation at almost every time. -/
lemma Γ_ode {ω : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) (h1 : ω ≠ 1 / 3) (h2 : ω ≠ 2 / 3) (h : Bool) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hb : s ∉ bad ω) :
    HasDerivAt (fun s => Γ ((ω, h), s)) (unsplit (A (grad (d := 1) u (Γ ((ω, h), s))))) s ∧
      Timelike (grad (d := 1) u (Γ ((ω, h), s))) ∧ u (Γ ((ω, h), s)) = s ∧
      256 * (Real.exp (-20) * (1 - 2 * s) ^ 2) ≤ q (grad (d := 1) u (Γ ((ω, h), s))) ∧
      q (grad (d := 1) u (Γ ((ω, h), s))) ≤ 256 * Real.exp 20 := by
  simp only [bad, mem_insert_iff, mem_singleton_iff, not_or] at hb
  obtain ⟨b1, b2, b3⟩ := hb
  rcases lt_or_gt_of_ne b1 with h3 | h3
  · have e : (fun s => Γ ((ω, h), s)) =ᶠ[𝓝 s] fun s => arc false h ω s := by
      filter_upwards [Iio_mem_nhds h3] with r hr
      simp only [Γ, ite_eq_left (show r ≤ 1 / 2 from le_of_lt hr)]
    have e' : Γ ((ω, h), s) = arc false h ω s := e.eq_of_nhds
    have c1 : (cell false h).c₀ = 0 := by cases h <;> rfl
    have c2 : (cell false h).κ = 1 := by cases h <;> rfl
    have key := arc_ode false h (ω := ω) (s := s) (by rw [c1, c2]; simpa using ⟨hω, hs.1, h3⟩)
      (by
        rw [c1, c2, zero_add, one_mul, zero_add, one_mul]
        refine traj_ode hω h2 ⟨hs.1, h3⟩ fun h4 => b2 ?_
        have := rt_sq h3.le
        rw [show rt s = 9 * ω - 6 by linarith] at this
        linarith)
    rw [c1, c2, zero_add, one_mul] at key
    rw [e']
    exact ⟨key.1.congr_of_eventuallyEq e, key.2⟩
  · have e : (fun s => Γ ((ω, h), s)) =ᶠ[𝓝 s] fun s => arc true h ω s := by
      filter_upwards [Ioi_mem_nhds h3] with r hr
      simp only [Γ, ite_eq_right (not_le.2 (show 1 / 2 < r from hr))]
    have e' : Γ ((ω, h), s) = arc true h ω s := e.eq_of_nhds
    have c1 : (cell true h).c₀ = 1 := by cases h <;> rfl
    have c2 : (cell true h).κ = -1 := by cases h <;> rfl
    have h5 : 1 - s ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hs.2], by linarith⟩
    have key := arc_ode true h (ω := ω) (s := s) (by
        rw [c1, c2, neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]
        exact ⟨one_sub_mem hω, h5⟩)
      (by
        rw [c1, c2, neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]
        refine traj_ode (one_sub_mem hω) (fun h6 => h1 (by linarith)) h5 fun h4 => b3 ?_
        have := rt_sq h5.2.le
        rw [show rt (1 - s) = 9 * (1 - ω) - 6 by linarith] at this
        linarith)
    rw [c1, c2, show (1 - 2 * (1 + -1 * s)) ^ 2 = (1 - 2 * s) ^ 2 by ring] at key
    rw [e']
    exact ⟨key.1.congr_of_eventuallyEq e, key.2⟩

lemma ae_α {P : ℝ × Bool → Prop}
    (h : ∀ ω ∈ Ioo (0 : ℝ) 1, ω ≠ 1 / 3 → ω ≠ 2 / 3 → ∀ b, P (ω, b)) : ∀ᵐ w ∂α, P w := by
  have h1 : ∀ᵐ ω ∂(volume.restrict (Ioo (0 : ℝ) 1)), ω ∈ Ioo (0 : ℝ) 1 ∧ ω ≠ 1 / 3 ∧ ω ≠ 2 / 3 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (Measure.ae_ne volume (1 / 3 : ℝ)),
      ae_restrict_of_ae (Measure.ae_ne volume (2 / 3 : ℝ))] with ω a b c using ⟨a, b, c⟩
  have h2 : ∀ᵐ w ∂α, w.1 ∈ Ioo (0 : ℝ) 1 ∧ w.1 ≠ 1 / 3 ∧ w.1 ≠ 2 / 3 :=
    Measure.quasiMeasurePreserving_fst.ae h1
  filter_upwards [h2] with w hw using h w.1 hw.1 hw.2.1 hw.2.2 w.2

lemma ae_time {ω : ℝ} {P : ℝ → Prop} (h : ∀ s ∈ Ioo (0 : ℝ) 1, s ∉ bad ω → P s) :
    ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), P s := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae ((countable_bad ω).ae_notMem volume)] with s h1 h2 using h s h1 h2

/-- The differential of `u`, set to `0` on the faces. -/
noncomputable def du : (Fin 2 → ℝ) → ℝ × EuclideanSpace ℝ (Fin 1) :=
  (openSlab 1).indicator (grad (d := 1) u)

lemma measurable_du : Measurable du := measurable_grad_indicator (d := 1) u

lemma du_Γ {ω : ℝ} (hω : ω ∈ Ioo (0 : ℝ) 1) (h : Bool) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    du (Γ ((ω, h), s)) = grad (d := 1) u (Γ ((ω, h), s)) :=
  indicator_of_mem (show Γ ((ω, h), s) ∈ openSlab 1 from Γ_interior hω h hs) _

/-- **The mass `ρ dt dx` is foliated by trajectories of `A (du)`**, with jumps from `P` to `Q`. -/
theorem isFoliated : IsFoliated (d := 1) (mass (d := 1) ρ) du α Γ where
  measurable := measurable_Γ
  map_eq := map_Γ
  interior := ae_α fun ω hω _ _ b s hs => Γ_interior hω b hs
  causal := ae_α fun ω _ _ _ b s _ s' _ h => Γ_causal ω b h
  deriv := ae_α fun ω hω h1 h2 b => ae_time fun s hs hb => by
    rw [du_Γ hω b hs]; exact (Γ_ode hω h1 h2 b hs hb).1

instance : IsProbabilityMeasure (mass (d := 1) ρ) := isFoliated.isProbabilityMeasure

lemma du_ae : du =ᵐ[mass (d := 1) ρ] grad (d := 1) u := by
  filter_upwards [isFoliated.ae_interior] with x hx using indicator_of_mem hx _

lemma ae_mass_of {P : (Fin 2 → ℝ) → Prop} (hP : MeasurableSet {x | P x})
    (h : ∀ ω ∈ Ioo (0 : ℝ) 1, ω ≠ 1 / 3 → ω ≠ 2 / 3 → ∀ b, ∀ s ∈ Ioo (0 : ℝ) 1, s ∉ bad ω →
      P (Γ ((ω, b), s))) : ∀ᵐ x ∂(mass (d := 1) ρ), P x := by
  rw [← map_Γ, ae_map_iff measurable_Γ.aemeasurable hP]
  refine (Measure.ae_prod_iff_ae_ae (measurable_Γ hP)).2 ?_
  exact ae_α fun ω hω h1 h2 b => ae_time fun s hs hb => h ω hω h1 h2 b s hs hb

lemma timelike_du : ∀ᵐ x ∂(mass (d := 1) ρ), Timelike (du x) := by
  refine ae_mass_of (measurableSet_lt measurable_du.snd.norm measurable_du.fst)
    fun ω hω h1 h2 b s hs hb => ?_
  rw [du_Γ hω b hs]; exact (Γ_ode hω h1 h2 b hs hb).2.1

lemma integrable_log_time :
    Integrable (fun s : ℝ => Real.log (1 - 2 * s)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h1 : IntervalIntegrable Real.log volume (-1) 1 := intervalIntegral.intervalIntegrable_log'
  have h2 := h1.comp_mul_left (c := 2)
  have h3 := h2.comp_sub_left (1 / 2)
  have h4 : IntervalIntegrable (fun s : ℝ => Real.log (1 - 2 * s)) volume 0 1 := by
    refine (IntervalIntegrable.symm ?_)
    convert h3 using 1
    · funext s; congr 1; ring
    · norm_num
    · norm_num
  exact (h4.1).mono_set Ioo_subset_Ioc_self

lemma integrable_log_q : Integrable (fun x => 1 / 2 * Real.log (q (du x))) (mass (d := 1) ρ) := by
  have hm : Measurable fun x => 1 / 2 * Real.log (q (du x)) :=
    (Real.measurable_log.comp (continuous_q.measurable.comp measurable_du)).const_mul _
  rw [← map_Γ, integrable_map_measure hm.aestronglyMeasurable measurable_Γ.aemeasurable]
  have h1 : Integrable (fun z : (ℝ × Bool) × ℝ => 200 + |Real.log (1 - 2 * z.2)|)
      (α.prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
    (integrable_const _).add ((integrable_log_time.comp_snd α).abs)
  refine h1.mono' (hm.comp measurable_Γ).aestronglyMeasurable ?_
  have hmeas : Measurable fun z : (ℝ × Bool) × ℝ => 200 + |Real.log (1 - 2 * z.2)| :=
    measurable_const.add (continuous_abs.measurable.comp (Real.measurable_log.comp (by fun_prop)))
  refine (Measure.ae_prod_iff_ae_ae
    (measurableSet_le (hm.comp measurable_Γ).norm hmeas)).2 ?_
  refine ae_α fun ω hω h1 h2 b => ae_time (ω := ω) fun s hs hb => ?_
  obtain ⟨_, _, _, q1, q2⟩ := Γ_ode hω h1 h2 b hs hb
  simp only [Function.comp, du_Γ hω b hs, Real.norm_eq_abs]
  generalize q (grad (d := 1) u (Γ ((ω, b), s))) = Q at *
  have hs2 : 1 - 2 * s ≠ 0 := fun h => hb (by left; linarith)
  have hpos : 0 < 256 * (Real.exp (-20) * (1 - 2 * s) ^ 2) := by positivity
  have hQ := hpos.trans_le q1
  have l1 := Real.log_le_log hpos q1
  have l2 := Real.log_le_log hQ q2
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow] at l1
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp] at l2
  have l3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 256 by norm_num)
  have l4 := Real.log_nonneg (show (1 : ℝ) ≤ 256 by norm_num)
  have l5 := neg_abs_le (Real.log (1 - 2 * s))
  have l6 := abs_nonneg (Real.log (1 - 2 * s))
  push_cast at l1
  rw [abs_le]; constructor <;> linarith

/-! ## Uniqueness of the maximizer -/

/-- A monotone function on `(0, 1)` with values in `[0, 1]` and derivative `1` almost everywhere is the
identity. -/
lemma eq_id_of_deriv {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo 0 1))
    (h01 : ∀ s ∈ Ioo (0 : ℝ) 1, f s ∈ Icc (0 : ℝ) 1)
    (hd : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), deriv f s = 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    f s = s := by
  have key : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1, a ≤ b → b - a ≤ f b - f a := by
    intro a ha b hb hab
    have hsub : Icc a b ⊆ Ioo 0 1 := fun x hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
    have hm : MonotoneOn f (uIcc a b) := by rw [uIcc_of_le hab]; exact hf.mono hsub
    have h1 := hm.intervalIntegral_deriv_mem_uIcc
    rw [uIcc_of_le (sub_nonneg.2 (hf ha hb hab))] at h1
    have h2 : ∫ x in a..b, deriv f x = ∫ _ in a..b, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have h3 := (ae_restrict_iff' measurableSet_Ioo).1 hd
      filter_upwards [h3] with x hx hx'
      rw [uIoc_of_le hab] at hx'
      exact hx (hsub ⟨hx'.1.le, hx'.2⟩)
    rw [h2, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
    exact h1.2
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set b := max s (1 - ε) with hb
    have hb1 : b < 1 := max_lt hs.2 (by linarith)
    have hb' : b ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans_le (le_max_left _ _), hb1⟩
    have h1 := key s hs b hb' (le_max_left _ _)
    linarith [(h01 b hb').2, le_max_right s (1 - ε)]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set a := min s ε with ha
    have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hs.1 hε, (min_le_left _ _).trans_lt hs.2⟩
    have h1 := key a ha' s hs (min_le_left _ _)
    linarith [(h01 a ha').1, min_le_right s ε]

lemma ρ_pos_ae : ∀ᵐ x : Fin 2 → ℝ, x 0 ∈ Ioo (0 : ℝ) 1 → 0 < ρ x := by
  have hc : ∀ c : ℝ, {x : ℝ | dist0 x = c}.Countable := by
    intro c
    refine ((countable_range fun n : ℤ => (n : ℝ) + c).union
      (countable_range fun n : ℤ => (n : ℝ) - c)).mono fun x hx => ?_
    have hx : |x - round x| = c := hx
    rcases abs_choice (x - round x) with h | h
    · exact Or.inl ⟨round x, by simp only; linarith⟩
    · exact Or.inr ⟨round x, by simp only; linarith⟩
  have h1 : ∀ᵐ z : ℝ × ℝ, dist0 z.2 ≠ 0 ∧ dist0 z.2 ≠ 1 / 2 ∧ dist0 z.2 ≠ z.1 - 1 / 4 := by
    have hm := measurable_dist0
    have hm' : MeasurableSet {z : ℝ × ℝ | dist0 z.2 ≠ 0 ∧ dist0 z.2 ≠ 1 / 2 ∧
        dist0 z.2 ≠ z.1 - 1 / 4} := by
      simp only [ofPred_and]
      repeat' apply MeasurableSet.inter
      all_goals exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae hm').2 (Eventually.of_forall fun t => ?_)
    filter_upwards [(hc 0).ae_notMem volume, (hc (1 / 2)).ae_notMem volume,
      (hc (t - 1 / 4)).ae_notMem volume] with x a b c using ⟨a, b, c⟩
  have h2 := (volume_preserving_finTwoArrow ℝ).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with x hx h0
  obtain ⟨a, b, c⟩ := hx
  have a : dist0 (x 1) ≠ 0 := a
  have b : dist0 (x 1) ≠ 1 / 2 := b
  have c : dist0 (x 1) ≠ x 0 - 1 / 4 := c
  exact ρ_pos h0 (lt_of_le_of_ne (dist0_nonneg _) (Ne.symm a)) (lt_of_le_of_ne (dist0_le _) b)
    fun h => c (by unfold nullP at h; linarith)

/-- An isotone function whose differential is `du` almost everywhere is equal to `u` on the box. -/
lemma eqOn_of_grad {σ : (Fin 2 → ℝ) → ℝ} (hσ : IsIsotone (d := 1) σ)
    (h : grad (d := 1) σ =ᵐ[mass (d := 1) ρ] du) : EqOn σ u (box 1) := by
  -- `σ = u` along almost every trajectory
  have h1 : ∀ᵐ w ∂α, ∀ s ∈ Ioo (0 : ℝ) 1, σ (Γ (w, s)) = s := by
    have h2 := ae_of_ae_map measurable_Γ.aemeasurable (by rw [map_Γ]; exact h)
    have h3 := Measure.ae_ae_of_ae_prod h2
    have h4 : ∀ᵐ w ∂α, w.1 ∈ Ioo (0 : ℝ) 1 ∧ w.1 ≠ 1 / 3 ∧ w.1 ≠ 2 / 3 :=
      ae_α fun ω a b c _ => ⟨a, b, c⟩
    filter_upwards [h3, h4] with w hw hw' s hs
    obtain ⟨ω, b⟩ := w
    obtain ⟨hω, n1, n2⟩ := hw'
    have hin : ∀ s ∈ Ioo (0 : ℝ) 1, Γ ((ω, b), s) ∈ slab 1 := fun s hs =>
      ⟨(Γ_interior hω b hs).1.le, (Γ_interior hω b hs).2.le⟩
    refine eq_id_of_deriv (f := fun s => σ (Γ ((ω, b), s)))
      (fun s hs s' hs' hss => hσ.isotone _ (hin s hs) _ (hin s' hs') (Γ_causal ω b hss))
      (fun s hs => hσ.mem_Icc _ (hin s hs)) ?_ hs
    have h5 : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), s ∈ Ioo (0 : ℝ) 1 ∧ s ∉ bad ω :=
      ae_time fun s a b => ⟨a, b⟩
    filter_upwards [hw, h5] with s hs1 hs2
    obtain ⟨o1, o2, _⟩ := Γ_ode hω n1 n2 b hs2.1 hs2.2
    have hs3 : grad (d := 1) σ (Γ ((ω, b), s)) = grad (d := 1) u (Γ ((ω, b), s)) := by
      rw [← du_Γ hω b hs2.1]; exact hs1
    have hdiff : DifferentiableWithinAt ℝ σ (slab 1) (Γ ((ω, b), s)) := by
      by_contra hd
      have h0 : grad (d := 1) σ (Γ ((ω, b), s)) = 0 := by
        ext <;> simp [grad, fderivWithin_zero_of_not_differentiableWithinAt hd]
      rw [← hs3, h0] at o2
      simp [Timelike] at o2
    have h6 := (hdiff.hasFDerivWithinAt.hasFDerivAt
      (slab_mem_nhds (d := 1) (Γ_interior hω b hs2.1))).comp_hasDerivAt s o1
    rw [fderivWithin_eq_pair (d := 1), split_unsplit, hs3, pair_A_self o2] at h6
    exact h6.deriv
  -- hence on a dense subset of the box
  have hdense : ∀ V : Set (Fin 2 → ℝ), IsOpen V → V.Nonempty → V ⊆ box 1 → (∀ x ∈ V, x 0 ∈ Ioo (0 : ℝ) 1) →
      ∃ y ∈ V, σ y = u y := by
    intro V hV hne hsub hint
    by_contra hcon
    push Not at hcon
    have h2 : mass (d := 1) ρ V = 0 := by
      rw [← map_Γ, Measure.map_apply measurable_Γ hV.measurableSet, Measure.measure_prod_null
        (measurable_Γ hV.measurableSet)]
      have h4 : ∀ᵐ w ∂α, w.1 ∈ Ioo (0 : ℝ) 1 ∧ w.1 ≠ 1 / 3 ∧ w.1 ≠ 2 / 3 :=
        ae_α fun ω a b c _ => ⟨a, b, c⟩
      filter_upwards [h1, h4] with w hw hw'
      have h5 : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), Γ (w, s) ∉ V := by
        refine ae_time (ω := w.1) fun s hs hb hV' => hcon _ hV' ?_
        rw [hw s hs]
        exact (Γ_ode hw'.1 hw'.2.1 hw'.2.2 w.2 hs hb).2.2.1.symm
      exact measure_eq_zero_iff_ae_notMem.2 h5
    have h3 : volume V = 0 := by
      rw [mass, withDensity_apply _ hV.measurableSet, Measure.restrict_restrict hV.measurableSet,
        inter_eq_left.2 hsub, lintegral_eq_zero_iff measurable_ρ.ennreal_ofReal] at h2
      have h4 := (ae_restrict_iff' hV.measurableSet).1 h2
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [h4, ρ_pos_ae] with x hx hx' hxV
      have h5 := hx hxV
      have h6 := hx' (hint x hxV)
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h5
      linarith
    exact hV.measure_ne_zero volume hne h3
  -- and everywhere by monotonicity and continuity of `u`
  have hlip : ∀ x y : Fin 2 → ℝ, |u x - u y| ≤ 32 * dist x y := fun x y => by
    have := u_lipschitz.dist_le_mul x y
    rwa [Real.dist_eq] at this
  intro x hx
  have hx0 : x 0 ∈ Icc (0 : ℝ) 1 := ⟨hx.1 0, hx.2 0⟩
  have hx1 : x 1 ∈ Icc (0 : ℝ) 1 := ⟨hx.1 1, hx.2 1⟩
  have hxs : x ∈ slab 1 := hx0
  have hbox : ∀ y : Fin 2 → ℝ, y 0 ∈ Icc (0 : ℝ) 1 → y 1 ∈ Icc (0 : ℝ) 1 → y ∈ box 1 := fun y h h' =>
    ⟨Fin.forall_fin_two.2 ⟨h.1, h'.1⟩, Fin.forall_fin_two.2 ⟨h.2, h'.2⟩⟩
  -- a point of the open box, close to `x 1`
  have hnear : ∀ r > 0, ∃ c ∈ Ioo (0 : ℝ) 1, |c - x 1| < r := by
    intro r hr
    rcases le_total (x 1) (1 / 2) with h' | h'
    · refine ⟨x 1 + min (r / 2) (1 / 4), ⟨by linarith [hx1.1, lt_min (half_pos hr) (by norm_num : (0 : ℝ) < 1 / 4)],
        by linarith [min_le_right (r / 2) (1 / 4 : ℝ)]⟩, ?_⟩
      rw [add_sub_cancel_left, abs_of_pos (lt_min (half_pos hr) (by norm_num))]
      linarith [min_le_left (r / 2) (1 / 4 : ℝ)]
    · refine ⟨x 1 - min (r / 2) (1 / 4), ⟨by linarith [min_le_right (r / 2) (1 / 4 : ℝ)],
        by linarith [hx1.2, lt_min (half_pos hr) (by norm_num : (0 : ℝ) < 1 / 4)]⟩, ?_⟩
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos (lt_min (half_pos hr) (by norm_num))]
      linarith [min_le_left (r / 2) (1 / 4 : ℝ)]
  have hdist : ∀ y : Fin 2 → ℝ, ∀ r > 0, |y 0 - x 0| < r → |y 1 - x 1| < r → dist y x < r :=
    fun y r hr h h' => (dist_pi_lt_iff hr).2 (Fin.forall_fin_two.2 ⟨h, h'⟩)
  have opn : ∀ (r e : ℝ), IsOpen {y : Fin 2 → ℝ | y 0 ∈ Ioo (0 : ℝ) 1 ∧ y 1 ∈ Ioo (0 : ℝ) 1 ∧
      |y 0 - x 0| < r ∧ |y 1 - x 1| < e * (y 0 - x 0)} := by
    intro r e
    simp only [mem_Ioo, ofPred_and]
    repeat' apply IsOpen.inter
    all_goals exact isOpen_lt (by fun_prop) (by fun_prop)
  refine le_antisymm ?_ ?_
  · rcases hx0.2.eq_or_lt with h1' | h1'
    · rw [u_top h1']; exact (hσ.mem_Icc x hxs).2
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set r := min (ε / 32) (1 - x 0) with hr
    have hr0 : 0 < r := lt_min (by positivity) (by linarith)
    obtain ⟨c, hc, hc'⟩ := hnear (r / 2) (by positivity)
    obtain ⟨y, ⟨y0, y1, y2, y3⟩, hy⟩ := hdense _ (opn r 1)
      ⟨![x 0 + r / 2, c], ⟨by simp; linarith [hx0.1], by simp; linarith [min_le_right (ε / 32) (1 - x 0)]⟩,
        by simpa using hc, by simp; rw [abs_of_pos (half_pos hr0)]; linarith, by simpa using hc'⟩
      (fun y hy => hbox y (Ioo_subset_Icc_self hy.1) (Ioo_subset_Icc_self hy.2.1)) (fun y hy => hy.1)
    rw [one_mul] at y3
    have hyx : 0 < y 0 - x 0 := (abs_nonneg _).trans_lt y3
    have h2 := hσ.isotone x hxs y (Ioo_subset_Icc_self y0) (causalLE_iff.2 y3.le)
    have h3 := hdist y r hr0 y2 (y3.trans (by rwa [abs_of_pos hyx] at y2))
    have h4 := (abs_le.1 (hlip y x)).2
    have h5 := min_le_left (ε / 32) (1 - x 0)
    rw [hy] at h2
    have h6 : dist y x < ε / 32 := h3.trans_le h5
    linarith
  · rcases hx0.1.eq_or_lt with h1' | h1'
    · rw [u_bottom h1'.symm]; exact (hσ.mem_Icc x hxs).1
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set r := min (ε / 32) (x 0) with hr
    have hr0 : 0 < r := lt_min (by positivity) (by linarith)
    obtain ⟨c, hc, hc'⟩ := hnear (r / 2) (by positivity)
    obtain ⟨y, ⟨y0, y1, y2, y3⟩, hy⟩ := hdense _ (opn r (-1))
      ⟨![x 0 - r / 2, c], ⟨by simp; linarith [hx0.1, min_le_right (ε / 32) (x 0)], by simp; linarith [hx0.2]⟩,
        by simpa using hc, by simp; rw [abs_of_pos (half_pos hr0)]; linarith, by simpa using hc'⟩
      (fun y hy => hbox y (Ioo_subset_Icc_self hy.1) (Ioo_subset_Icc_self hy.2.1)) (fun y hy => hy.1)
    rw [neg_one_mul, neg_sub] at y3
    have hyx : 0 < x 0 - y 0 := (abs_nonneg _).trans_lt y3
    have h2 := hσ.isotone y (Ioo_subset_Icc_self y0) x hxs (causalLE_iff.2 (by
      rw [abs_sub_comm]; exact y3.le))
    have h3 := hdist y r hr0 y2 (y3.trans (by rwa [abs_sub_comm, abs_of_pos hyx] at y2))
    have h4 := (abs_le.1 (hlip y x)).1
    have h5 := min_le_left (ε / 32) (x 0)
    rw [hy] at h2
    have h6 : dist y x < ε / 32 := h3.trans_le h5
    linarith

end EntropicTime.WeakFail
