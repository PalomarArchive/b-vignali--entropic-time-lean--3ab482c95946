module

public import Mathlib
public import EntropicTime.JumpLow5

/-!
# A jump with a density bounded below (Theorem 10.7), part 6: the density along a trajectory

The density with weight normalized at the time `1/2` is `1 / rat` along each trajectory, where `rat` is
the ratio of the spreading of the trajectories divided by the ratio of the speeds. For the trajectories
which start at distance at most `1/20` of the null segment, `rat` is bounded above, uniformly up to the
faces, and bounded below away from the faces.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump.Low

/-- The logarithm of the spreading, along a curve `R`. -/
noncomputable def spr (L c : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, velR L c (s, R s)

/-- The inverse of the density along a curve, normalized at the time `1/2`. -/
noncomputable def rat (L c : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (spr L c R t - spr L c R (1 / 2)) *
    (sp (profT L c) (profR L c) (1 / 2, R (1 / 2)) / sp (profT L c) (profR L c) (t, R t))

lemma sol_strip {L : ℝ} {g : ℝ × ℝ → ℝ} {R : ℝ → ℝ} (hR : IsSol L g 0 1 R) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (t, R t) ∈ strip L := ⟨ht, (hR t ht).1⟩

/-- A function whose derivative is nonnegative on a subinterval of `[0, 1]`. -/
lemma mono_of {F F' : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (F' t) (Icc 0 1) t) (h0 : ∀ t ∈ Icc a b, 0 ≤ F' t) :
    MonotoneOn F (Icc a b) := by
  have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht => ((hd t (hsub ht)).mono hsub).continuousWithinAt) (f' := F') (fun t ht => ?_)
    (fun t ht => ?_)
  · rw [interior_Icc] at ht ⊢
    exact (hd t (hsub (Ioo_subset_Icc_self ht))).mono (Ioo_subset_Icc_self.trans hsub)
  · rw [interior_Icc] at ht
    exact h0 t (Ioo_subset_Icc_self ht)

section
variable {L c : ℝ} (hL : 4 < L) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
include hL hc

lemma hasDeriv_spr {R : ℝ → ℝ} (hR : IsSol L (vel L c) 0 1 R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (spr L c R) (velR L c (t, R t)) (Icc 0 1) t := by
  have hf : ContinuousOn (fun s => velR L c (s, R s)) (Icc 0 1) :=
    (flowData hL hc).cont_deriv.comp (f := fun s => (s, R s)) (continuousOn_id.prodMk hR.continuousOn)
      fun s hs => sol_strip hR hs
  have hfi : IntervalIntegrable (fun s => velR L c (s, R s)) volume 0 1 :=
    (hf.mono (by simp)).intervalIntegrable
  have : Fact (t ∈ Icc (0 : ℝ) 1) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hfi.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2))
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

lemma near_sol {R : ℝ → ℝ} (hR : IsSol L (vel L c) 0 1 R) (h0 : R 0 ≤ 1 / 20) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Near L t (R t) :=
  ⟨sol_strip hR ht, (sol_antitone hL hc le_rfl le_rfl hR (by simp) ht ht.1).trans h0⟩

/-- The variation of the spreading is controlled by the variation of `log r`. -/
lemma spr_var : ∃ C > 0, ∀ R, IsSol L (vel L c) 0 1 R → R 0 ≤ 1 / 20 → ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ t ∈ Icc (0 : ℝ) 1, |spr L c R t - spr L c R s| ≤ C * |Real.log (R t) - Real.log (R s)| := by
  obtain ⟨C, hC, H⟩ := velR_le hL hc
  refine ⟨C, hC, fun R hR h0 => ?_⟩
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => Real.log (R t)) (vel L c (t, R t) / R t)
      (Icc 0 1) t := fun t ht => (hR t ht).2.log (hR t ht).1.1.ne'
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, |velR L c (t, R t)| ≤ -(C * (vel L c (t, R t) / R t)) := fun t ht => by
    have hn := near_sol hL hc hR h0 ht
    have h1 := H hn
    have h2 := vel_neg hL hc hn.mem
    have h3 := hn.r_pos
    rw [abs_of_neg h2] at h1
    have : -(C * (vel L c (t, R t) / R t)) = C * -vel L c (t, R t) / R t := by ring
    rw [this, le_div_iff₀ h3]; linarith
  have m1 := mono_of (F := fun t => -(spr L c R t + C * Real.log (R t))) (a := 0) (b := 1) le_rfl le_rfl
    (fun t ht => ((hasDeriv_spr hL hc hR ht).add ((hd t ht).const_mul C)).neg) fun t ht => by
      have := hv t ht; have := le_abs_self (velR L c (t, R t)); linarith
  have m2 := mono_of (F := fun t => spr L c R t - C * Real.log (R t)) (a := 0) (b := 1) le_rfl le_rfl
    (fun t ht => (hasDeriv_spr hL hc hR ht).sub ((hd t ht).const_mul C)) fun t ht => by
      have := hv t ht; have := neg_abs_le (velR L c (t, R t)); linarith
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      |spr L c R t - spr L c R s| ≤ C * |Real.log (R t) - Real.log (R s)| := by
    intro s hs t ht hst
    have h1 := m1 hs ht hst
    have h2 := m2 hs ht hst
    simp only at h1 h2
    have h3 : Real.log (R t) ≤ Real.log (R s) :=
      Real.log_le_log (hR t ht).1.1 (sol_antitone hL hc le_rfl le_rfl hR hs ht hst)
    rw [abs_of_nonpos (by linarith : Real.log (R t) - Real.log (R s) ≤ 0), abs_le]
    constructor <;> linarith
  intro s hs t ht
  rcases le_total s t with h | h
  · exact key s hs t ht h
  · rw [abs_sub_comm, abs_sub_comm (Real.log (R t))]; exact key t ht s hs h

/-- The spreading in the past of the time `1/2`. -/
lemma spr_past : ∃ C > 0, ∀ R, IsSol L (vel L c) 0 1 R → R 0 ≤ 1 / 20 → ∀ t ∈ Icc (0 : ℝ) (1 / 2),
    Real.exp (spr L c R t - spr L c R (1 / 2)) ≤ C / ((2 * t + R t) * √(2 * t + R t)) := by
  obtain ⟨C, hC, H⟩ := velR_ge hL hc
  refine ⟨Real.exp C * (2 * √2), by positivity, fun R hR h0 t ht => ?_⟩
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 2 * t + R t := fun t ht => by linarith [ht.1, (hR t ht).1.1]
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => Real.log (2 * t + R t))
      ((2 * 1 + vel L c (t, R t)) / (2 * t + R t)) (Icc 0 1) t := fun t ht =>
    (((hasDerivWithinAt_id t _).const_mul 2).add (hR t ht).2).log (hpos t ht).ne'
  have m := mono_of (F := fun t => spr L c R t + 3 / 2 * Real.log (2 * t + R t) + C * t) (a := 0)
    (b := 1 / 2) le_rfl (by norm_num) (fun t ht => ((hasDeriv_spr hL hc hR ht).add
      ((hd t ht).const_mul (3 / 2))).add ((hasDerivWithinAt_id t _).const_mul C)) fun t ht => by
      have := H (near_sol hL hc hR h0 (hsub ht)) ht.2
      rw [mul_one, mul_one]
      have e : 3 / 2 * ((2 + vel L c (t, R t)) / (2 * t + R t)) =
        3 / 2 * (2 + vel L c (t, R t)) / (2 * t + R t) := by ring
      rw [e]; linarith
  have h1 := m ht (right_mem_Icc.2 (by norm_num)) ht.2
  simp only at h1
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h2 : Real.log (2 * (1 / 2) + R (1 / 2)) ≤ Real.log 2 := by
    refine Real.log_le_log (hpos _ hh) ?_
    linarith [(near_sol hL hc hR h0 hh).small]
  have hv := hpos t (hsub ht)
  have e : ∀ x : ℝ, 0 < x → Real.exp (3 / 2 * Real.log x) = x * √x := fun x hx => by
    have : 3 / 2 * Real.log x = Real.log x + Real.log √x := by rw [Real.log_sqrt hx.le]; ring
    rw [this, Real.exp_add, Real.exp_log hx, Real.exp_log (Real.sqrt_pos.2 hx)]
  calc _ ≤ Real.exp (C + 3 / 2 * Real.log 2 - 3 / 2 * Real.log (2 * t + R t)) := by
        refine Real.exp_le_exp.2 ?_
        have : 0 ≤ C * t := mul_nonneg hC.le ht.1
        linarith
    _ = _ := by rw [Real.exp_sub, Real.exp_add, e 2 (by norm_num), e _ hv]

/-- Each trajectory keeps its order of distance to the null segment. -/
lemma low_curve {δ : ℝ} (hδ : 0 < δ) : ∃ κ > 0, κ ≤ 1 ∧ ∀ R, IsSol L (vel L c) 0 1 R → R 0 ≤ 1 / 20 →
    ∀ s ∈ Icc δ 1, ∀ t ∈ Icc δ 1, κ * R s ≤ R t := by
  obtain ⟨κ, hκ, H⟩ := barrier_lin hL hc (δ := 2 * δ) (by linarith)
  refine ⟨min κ 1, by positivity, min_le_right _ _, fun R hR h0 s hs t ht => ?_⟩
  have hδ1 : δ ≤ 1 := hs.1.trans hs.2
  have hsub : ∀ s ∈ Icc δ 1, s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨hδ.le.trans hs.1, hs.2⟩
  have hd : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.le, hδ1⟩
  have h1 := H δ t R hδ.le ht.1 ht.2 (hR.mono hδ.le ht.2) (near_sol hL hc hR h0 hd).small
    (by linarith [(hR δ hd).1.1])
  have h2 := sol_antitone hL hc le_rfl le_rfl hR hd (hsub s hs) hs.1
  have h3 := (hR s (hsub s hs)).1.1
  calc min κ 1 * R s ≤ κ * R δ := by gcongr; exact min_le_left _ _
    _ ≤ _ := h1

/-- **The upper bound of `rat`**, uniform up to the faces: the density is bounded below. -/
theorem rat_le : ∃ C > 0, ∀ R, IsSol L (vel L c) 0 1 R → R 0 ≤ 1 / 20 → ∀ t ∈ Icc (0 : ℝ) 1,
    rat L c R t ≤ C := by
  obtain ⟨k₁, h1, k₂, h2, H⟩ := sp_bounds hL hc
  obtain ⟨C₀, hC₀, H₀⟩ := kT_le_mid hL hc (δ := 1 / 2) (by norm_num)
  obtain ⟨C₁, hC₁, H₁⟩ := spr_past hL hc
  obtain ⟨C₂, hC₂, H₂⟩ := spr_var hL hc
  obtain ⟨k, hk, Hk⟩ := kT_ge_past hL hc
  obtain ⟨k', hk', Hk'⟩ := kT_ge_future hL hc
  obtain ⟨κ, hκ, hκ1, Hκ⟩ := low_curve hL hc (δ := 1 / 2) (by norm_num)
  refine ⟨max (C₁ * (k₂ * C₀ / (k₁ * k))) (Real.exp (C₂ * -Real.log κ) * (k₂ * C₀ / (k₁ * k' * √κ))),
    by positivity, fun R hR h0 t ht => ?_⟩
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have n1 := near_sol hL hc hR h0 hh
  have n2 := near_sol hL hc hR h0 ht
  have r1 := n1.r_pos
  have r2 := n2.r_pos
  have a1 : sp (profT L c) (profR L c) (1 / 2, R (1 / 2)) ≤ k₂ * C₀ * √(R (1 / 2)) := by
    refine (H n1).2.trans ?_
    rw [mul_assoc]; gcongr; exact H₀ n1 (by norm_num)
  have sp1 := (stripData hL hc).sp_pos n1.mem
  have sp2 := (stripData hL hc).sp_pos n2.mem
  unfold rat
  rcases le_total t (1 / 2) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have hv : 0 < 2 * t + R t := by linarith [ht.1]
    have b1 := H₁ R hR h0 t ⟨ht.1, h⟩
    have b2 : k₁ * (k * (√(R t) / ((2 * t + R t) * √(2 * t + R t)))) ≤
        sp (profT L c) (profR L c) (t, R t) := le_trans (by gcongr; exact Hk n2 h) (H n2).1
    have b3 : R (1 / 2) ≤ R t := sol_antitone hL hc le_rfl le_rfl hR ht hh h
    calc _ ≤ C₁ / ((2 * t + R t) * √(2 * t + R t)) * (k₂ * C₀ * √(R t) /
          (k₁ * (k * (√(R t) / ((2 * t + R t) * √(2 * t + R t)))))) := by
          have : sp (profT L c) (profR L c) (1 / 2, R (1 / 2)) ≤ k₂ * C₀ * √(R t) :=
            a1.trans (by gcongr)
          gcongr
      _ = _ := by field_simp
  · refine le_trans ?_ (le_max_right _ _)
    have b0 := Hκ R hR h0 (1 / 2) (by norm_num) t ⟨h, ht.2⟩
    have b3 : R t ≤ R (1 / 2) := sol_antitone hL hc le_rfl le_rfl hR hh ht h
    have b1 : spr L c R t - spr L c R (1 / 2) ≤ C₂ * -Real.log κ := by
      refine (le_abs_self _).trans ((H₂ R hR h0 _ hh t ht).trans ?_)
      gcongr
      have l1 := Real.log_le_log (by positivity) b0
      rw [Real.log_mul hκ.ne' r1.ne'] at l1
      have l2 := Real.log_le_log r2 b3
      rw [abs_of_nonpos (by linarith)]; linarith
    have b2 : k₁ * (k' * √(R t)) ≤ sp (profT L c) (profR L c) (t, R t) :=
      le_trans (by gcongr; exact Hk' n2 h) (H n2).1
    have b4 : √κ * √(R (1 / 2)) ≤ √(R t) := by
      rw [← Real.sqrt_mul hκ.le]; exact Real.sqrt_le_sqrt b0
    calc _ ≤ Real.exp (C₂ * -Real.log κ) * (k₂ * C₀ * √(R (1 / 2)) /
          (k₁ * (k' * (√κ * √(R (1 / 2)))))) := by
          have b5 : k₁ * (k' * (√κ * √(R (1 / 2)))) ≤ sp (profT L c) (profR L c) (t, R t) :=
            le_trans (by gcongr) b2
          gcongr
      _ = _ := by field_simp

/-- **The lower bound of `rat`** away from the faces: the density is bounded above there. -/
theorem le_rat {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) : ∃ k > 0, ∀ R, IsSol L (vel L c) 0 1 R →
    R 0 ≤ 1 / 20 → ∀ t ∈ Icc δ (1 - δ), k ≤ rat L c R t := by
  obtain ⟨k₁, h1, k₂, h2, H⟩ := sp_bounds hL hc
  obtain ⟨C₀, hC₀, H₀⟩ := kT_le_mid hL hc hδ
  obtain ⟨C₂, hC₂, H₂⟩ := spr_var hL hc
  obtain ⟨k', hk', Hk'⟩ := kT_ge_future hL hc
  obtain ⟨κ, hκ, hκ1, Hκ⟩ := low_curve hL hc hδ
  refine ⟨Real.exp (-(C₂ * -Real.log κ)) * (k₁ * k' * √κ / (k₂ * C₀)), by positivity,
    fun R hR h0 t ht => ?_⟩
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨hδ.le.trans ht.1, by linarith [ht.2]⟩
  have hhδ : (1 / 2 : ℝ) ∈ Icc δ 1 := ⟨hδ2, by norm_num⟩
  have htδ : t ∈ Icc δ 1 := ⟨ht.1, ht1.2⟩
  have n1 := near_sol hL hc hR h0 hh
  have n2 := near_sol hL hc hR h0 ht1
  have r1 := n1.r_pos
  have r2 := n2.r_pos
  have a1 : k₁ * (k' * √(R (1 / 2))) ≤ sp (profT L c) (profR L c) (1 / 2, R (1 / 2)) :=
    le_trans (by gcongr; exact Hk' n1 le_rfl) (H n1).1
  have a2 : sp (profT L c) (profR L c) (t, R t) ≤ k₂ * (C₀ * √(R t)) :=
    (H n2).2.trans (by gcongr; exact H₀ n2 ht)
  have sp1 := (stripData hL hc).sp_pos n1.mem
  have sp2 := (stripData hL hc).sp_pos n2.mem
  have b0 := Hκ R hR h0 _ hhδ t htδ
  have b0' := Hκ R hR h0 t htδ _ hhδ
  have b1 : -(C₂ * -Real.log κ) ≤ spr L c R t - spr L c R (1 / 2) := by
    have h3 := (neg_abs_le (spr L c R t - spr L c R (1 / 2)))
    refine le_trans (neg_le_neg ((H₂ R hR h0 _ hh t ht1).trans ?_)) h3
    gcongr
    have l1 := Real.log_le_log (by positivity) b0
    rw [Real.log_mul hκ.ne' r1.ne'] at l1
    have l2 := Real.log_le_log (by positivity) b0'
    rw [Real.log_mul hκ.ne' r2.ne'] at l2
    rw [abs_le]; constructor <;> linarith
  have b4 : √κ * √(R t) ≤ √(R (1 / 2)) := by
    rw [← Real.sqrt_mul hκ.le]; exact Real.sqrt_le_sqrt b0'
  unfold rat
  calc _ = Real.exp (-(C₂ * -Real.log κ)) * (k₁ * (k' * (√κ * √(R t))) / (k₂ * (C₀ * √(R t)))) := by
        field_simp
    _ ≤ _ := by
        have b5 : k₁ * (k' * (√κ * √(R t))) ≤ sp (profT L c) (profR L c) (1 / 2, R (1 / 2)) :=
          le_trans (by gcongr) a1
        gcongr

/-- `log (q (du))` along a trajectory. -/
theorem log_curve : ∃ C > 0, ∀ R, IsSol L (vel L c) 0 1 R → R 0 ≤ 1 / 20 → ∀ t ∈ Icc (0 : ℝ) 1,
    |Real.log (profT L c (t, R t) * (profT L c (t, R t) - 2 * profR L c (t, R t)))| ≤
      C * R (1 / 2) ^ (-(1 / 4) : ℝ) := by
  obtain ⟨C, hC, H⟩ := log_le hL hc
  obtain ⟨κ, hκ, hκ1, Hκ⟩ := low_curve hL hc (δ := 1 / 2) (by norm_num)
  refine ⟨C * κ ^ (-(1 / 4) : ℝ), by positivity, fun R hR h0 t ht => ?_⟩
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have r1 := (hR _ hh).1.1
  have h1 : κ * R (1 / 2) ≤ R t := by
    rcases le_total t (1 / 2) with h | h
    · exact (mul_le_of_le_one_left r1.le hκ1).trans (sol_antitone hL hc le_rfl le_rfl hR ht hh h)
    · exact Hκ R hR h0 _ (by norm_num) t ⟨h, ht.2⟩
  refine (H (near_sol hL hc hR h0 ht)).trans ?_
  rw [mul_assoc, ← Real.mul_rpow hκ.le r1.le]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)

end

end EntropicTime.Jump.Low
