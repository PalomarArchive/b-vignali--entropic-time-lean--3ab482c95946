module

public import Mathlib
public import EntropicTime.ThresholdMeas

/-!
# Finite entropy and uniqueness of the maximizer

Finite entropy, and uniqueness of the maximizer up to null sets.
-/

@[expose] public section

open Real Set Filter Topology SmoothFlow MeasureTheory
open scoped ContDiff ENNReal

namespace EntropicTime.Threshold
variable {k : ℕ}

/-! ### Integrability of the entropy density -/

lemma lintegral_log_shift (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal |log (t - c)| ≤
      ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal |log t| := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_sub_right_eq_self (fun t => (Ioo (-1 : ℝ) 1).indicator
      (fun t => ENNReal.ofReal |log t|) t) c]
  refine lintegral_mono fun t => ?_
  by_cases h : t ∈ Ioo (0 : ℝ) 1
  · have h' : t - c ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [h.1, hc.2], by linarith [h.2, hc.1]⟩
    rw [indicator_of_mem h, indicator_of_mem h']
  · rw [indicator_of_notMem h]; exact bot_le

lemma lintegral_log_finite : ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal |log t| < ⊤ := by
  have h : IntervalIntegrable log volume (-1) 1 := intervalIntegral.intervalIntegrable_log'
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at h
  have := h.abs.lintegral_lt_top
  exact this

lemma integrable_log_VV (hk : 1 ≤ k) :
    IntegrableOn (fun x : Sp k => log (VV x)) (Dm k) := by
  have hm : Measurable fun x : Sp k => log (VV x) :=
    measurable_log.comp contDiff_VV.continuous.measurable
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hms : Measurable fun z : (Fin (k + 1) → ℝ) × ℝ => (Fin.cons z.2 z.1 : Sp k) :=
    (Prof.mp_cons (k := k)).measurable
  have hm2 : Measurable fun x : Sp k => ENNReal.ofReal ‖log (VV x)‖ := hm.norm.ennreal_ofReal
  rw [← Prof.map_cons hk, lintegral_map hm2 hms, lintegral_prod
    (fun z : (Fin (k + 1) → ℝ) × ℝ => ENNReal.ofReal ‖log (VV (Fin.cons z.2 z.1 : Sp k))‖)
    (hm2.comp hms).aemeasurable]
  calc _ ≤ ∫⁻ _, (∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal |log t|) ∂(Prof.lab k) := by
        have h1 : ∀ᵐ w ∂(Prof.lab k), w ∈ Icc (0 : Fin (k + 1) → ℝ) 1 :=
          ae_restrict_mem measurableSet_Icc
        refine lintegral_mono_ae ?_
        filter_upwards [h1] with w hw
        have := lintegral_log_shift (w 0) ⟨hw.1 0, hw.2 0⟩
        exact this
    _ < ⊤ := by simpa using lintegral_log_finite

namespace Prof
variable (P : Prof k)

lemma q_refl {x : Sp k} (hx : x ∈ Oo k) : q (comps (fderiv ℝ P.G (refl x))) =
    q (comps (fderiv ℝ P.G x)) := by
  unfold q; rw [P.norm_comps_refl hx, P.comps_refl hx]

lemma q_mem {x : Sp k} (hx : x ∈ Oo k) (hv : VV x ≠ 0) (hv1 : |VV x| ≤ 1) :
    1 / 10 ^ 4 ≤ q (comps (fderiv ℝ P.G x)) ∧ q (comps (fderiv ℝ P.G x)) ≤ 1000 / |VV x| := by
  have key : ∀ x ∈ Oo k, 0 < VV x → VV x ≤ 1 → 1 / 10 ^ 4 ≤ q (comps (fderiv ℝ P.G x)) ∧
      q (comps (fderiv ℝ P.G x)) ≤ 1000 / VV x := by
    intro x hx hv hv1
    have hs : 0 < ZZ x := hx
    rw [(P.hasFDerivAt_G_pos hx hv).fderiv, q_cov, P.sq_eq hv hs]
    obtain ⟨-, c1, c2, c3, -, -, c4⟩ := P.cone (u := UU x) hv hs
    obtain ⟨hT, -⟩ := P.ST_le (u := UU x) hv hs
    have hA := (le_abs_self _).trans (P.A_small (i := 0) (j := 0) (l := 0) (by norm_num) (by norm_num)
      (by norm_num) (UU x) (VV x) (ZZ x))
    have hS := S_pos hv hs
    have e3 := S_mul_v (s := ZZ x) hv
    constructor
    · rw [div_le_div_iff₀ (by norm_num) hs]; linarith
    · rw [div_le_div_iff₀ hs hv]
      have h1 : S (VV x) (ZZ x) ^ 2 * P.T (UU x) (VV x) (ZZ x) ≤ S (VV x) (ZZ x) * 102 := by
        rw [pow_two, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) hS.le
      have h2 : P.sq (UU x) (VV x) (ZZ x) ≤ 9 * ZZ x + 306 * S (VV x) (ZZ x) := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 hv.le
      have h4 : ZZ x * VV x ≤ ZZ x := mul_le_of_le_one_right hs.le hv1
      linarith
  rcases lt_or_gt_of_ne hv with h | h
  · have := key (refl x) (refl_mem hx) (by rw [VV_refl]; linarith)
      (by rw [VV_refl]; exact (neg_le_abs _).trans hv1)
    rw [P.q_refl hx, VV_refl] at this
    rwa [abs_of_neg h]
  · rw [abs_of_pos h]; exact key x hx h (by rwa [abs_of_pos h] at hv1)

lemma timelike_pp {x : Sp k} (hx : x ∈ Oo k) : Timelike (P.pp x) := by
  have ht := P.timelike_G hx
  unfold pp Timelike at *
  simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul]
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

lemma ae_ne_VV : ∀ᵐ x : Sp k, VV x ≠ 0 := by
  have hms := mp_cons (k := k)
  have hm : MeasurableSet {x : Sp k | VV x ≠ 0} :=
    (contDiff_VV.continuous.measurable (measurableSet_singleton 0)).compl
  rw [← hms.map_eq]
  refine (ae_map_iff hms.measurable.aemeasurable hm).2 ?_
  refine (Measure.ae_prod_iff_ae_ae (hms.measurable hm)).2 (Eventually.of_forall fun w => ?_)
  have : ∀ᵐ t : ℝ, t ≠ w 0 := by simp [ae_iff]
  filter_upwards [this] with t ht
  exact sub_ne_zero.2 ht

lemma mu_ac (hk : 1 ≤ k) : P.mu ≪ (volume : Measure (Sp k)).restrict (box (k + 1)) := by
  obtain ⟨C, -, h⟩ := P.mu_bounds
  rw [← restrict_Dm hk]
  exact Measure.AbsolutelyContinuous.mk fun E hE h0 => by
    have := (h E hE).1; rw [h0, mul_zero] at this; exact le_antisymm this bot_le

lemma ac_mu (hk : 1 ≤ k) : (volume : Measure (Sp k)).restrict (box (k + 1)) ≪ P.mu := by
  obtain ⟨C, -, h⟩ := P.mu_bounds
  rw [← restrict_Dm hk]
  exact Measure.AbsolutelyContinuous.mk fun E hE h0 => by
    have := (h E hE).2; rw [h0, mul_zero] at this; exact le_antisymm this bot_le

lemma mu_le : ∃ C : ℝ, P.mu ≤ ENNReal.ofReal C • (volume : Measure (Sp k)).restrict (Dm k) := by
  obtain ⟨C, -, h⟩ := P.mu_bounds
  exact ⟨C, Measure.le_iff.2 fun E hE => by simpa using (h E hE).1⟩

/-- **The entropy is finite.** -/
theorem integrable_entropy (hk : 1 ≤ k) : Integrable (fun x => 1 / 2 * log (q (P.pp x))) P.mu := by
  obtain ⟨C, hC⟩ := P.mu_le
  have hm : Measurable fun x => 1 / 2 * log (q (P.pp x)) :=
    (measurable_log.comp (continuous_q.measurable.comp P.measurable_pp)).const_mul _
  suffices h : Integrable (fun x => 1 / 2 * log (q (P.pp x)))
      ((volume : Measure (Sp k)).restrict (Dm k)) from
    (h.smul_measure ENNReal.ofReal_ne_top).mono_measure hC
  have hfin : IsFiniteMeasure ((volume : Measure (Sp k)).restrict (Dm k)) := by
    rw [restrict_Dm hk]; exact ⟨by simp [volume_box]⟩
  have hi : Integrable (fun x : Sp k => (|log 4| + |log (1 / 10 ^ 4)| + |log 1000|) + |log (VV x)|)
      ((volume : Measure (Sp k)).restrict (Dm k)) :=
    (integrable_const _).add (integrable_log_VV hk).abs
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Dm, ae_restrict_of_ae ae_ne_VV] with x hx hv
  have hv1 : |VV x| ≤ 1 := by
    have h0 := hx.2.1; have h1 := hx.2.2 0
    rw [Fin.succ_zero_eq_one] at h1
    unfold VV; exact abs_le.2 ⟨by linarith [h0.1, h1.2], by linarith [h0.2, h1.1]⟩
  obtain ⟨q1, q2⟩ := P.q_mem hx.1 hv hv1
  have hq0 : 0 < q (comps (fderiv ℝ P.G x)) := lt_of_lt_of_le (by norm_num) q1
  have hVp : 0 < |VV x| := abs_pos.2 hv
  have e : log (q (P.pp x)) = log (q (comps (fderiv ℝ P.G x))) - log 4 := by
    unfold pp; rw [q_smul, ← Real.log_div hq0.ne' (by norm_num)]; congr 1; ring
  have l1 := Real.log_le_log (by norm_num) q1
  have l2 := Real.log_le_log hq0 q2
  rw [Real.log_div (by norm_num) hVp.ne', Real.log_abs] at l2
  rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have b1 := neg_abs_le (log (1 / 10 ^ 4)); have b2 := le_abs_self (log 1000)
  have b3 := neg_abs_le (log (VV x)); have b4 := abs_nonneg (log (VV x))
  have b5 := neg_abs_le (log 4); have b6 := le_abs_self (log 4)
  have b7 := abs_nonneg (log (1 / 10 ^ 4)); have b8 := abs_nonneg (log 1000)
  have : |log (q (comps (fderiv ℝ P.G x))) - log 4| ≤
      (|log 4| + |log (1 / 10 ^ 4)| + |log 1000|) + |log (VV x)| :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have := abs_nonneg (log (q (comps (fderiv ℝ P.G x))) - log 4)
  linarith

/-! ### Uniqueness of the maximizer -/

lemma tj_ut {w : Fin (k + 1) → ℝ} (h : ∀ s ∈ Ioo (0 : ℝ) 1, (Fin.cons s w : Sp k) ∈ Dm k)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : (1 + P.G (P.Gl (w, s))) / 2 = s := by
  unfold Gl
  rw [P.Gm_eq (h s hs), P.G_Ga' (h s hs)]; simp

/-- An isotone function with the same differential is equal to the entropic time almost everywhere. -/
theorem unique_of_grad (hk : 1 ≤ k) {σ : Sp k → ℝ} (hσ : IsIsotone (d := k + 1) σ)
    (hg : grad (d := k + 1) σ =ᵐ[P.mu] P.pp) :
    σ =ᵐ[volume.restrict (box (k + 1))] fun x => (1 + P.G x) / 2 := by
  have hf := P.foliated hk
  have hms : Measurable fun z : (Fin (k + 1) → ℝ) × ℝ => (Fin.cons z.2 z.1 : Sp k) :=
    (mp_cons (k := k)).measurable
  have hD : ∀ᵐ z ∂((lab k).prod (volume.restrict (Ioo (0 : ℝ) 1))), (Fin.cons z.2 z.1 : Sp k) ∈ Dm k := by
    have := ae_restrict_mem (μ := (volume : Measure (Sp k))) (measurableSet_Dm (k := k))
    rw [← map_cons hk] at this
    exact ae_of_ae_map hms.aemeasurable this
  have hg' : ∀ᵐ z ∂((lab k).prod (volume.restrict (Ioo (0 : ℝ) 1))),
      grad (d := k + 1) σ (P.Gl z) = P.pp (P.Gl z) := by
    rw [← hf.map_eq] at hg
    exact ae_of_ae_map hf.measurable.aemeasurable hg
  -- along almost every trajectory
  have h1 : ∀ᵐ w ∂(lab k), ∀ s ∈ Ioo (0 : ℝ) 1, σ (P.Gl (w, s)) = s := by
    filter_upwards [hf.interior, hf.causal, hf.deriv, Measure.ae_ae_of_ae_prod hg',
      Measure.ae_ae_of_ae_prod hD] with w hi hc hd hgw hDw
    set f : ℝ → ℝ := fun s => σ (P.Gl (w, s)) with hfdef
    have hin : ∀ s ∈ Ioo (0 : ℝ) 1, P.Gl (w, s) ∈ slab (k + 1) :=
      fun s hs => ⟨(hi s hs).1.le, (hi s hs).2.le⟩
    have hmono : MonotoneOn f (Ioo 0 1) := fun s hs s' hs' hss =>
      hσ.isotone _ (hin s hs) _ (hin s' hs') (hc s hs s' hs' hss)
    have h01 : ∀ s ∈ Ioo (0 : ℝ) 1, f s ∈ Icc (0 : ℝ) 1 := fun s hs => hσ.mem_Icc _ (hin s hs)
    have hder : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), deriv f s = 1 := by
      filter_upwards [hd, hgw, hDw, ae_restrict_mem measurableSet_Ioo] with s h1 h2 h3 hs
      have hx : P.Gl (w, s) ∈ Oo k := by
        unfold Gl; rw [P.Gm_eq h3]; exact (P.Ga'_mem h3).1
      have ht := P.timelike_pp hx
      by_cases hdiff : DifferentiableWithinAt ℝ σ (slab (k + 1)) (P.Gl (w, s))
      · have h4 := (hdiff.hasFDerivWithinAt.hasFDerivAt (slab_mem_nhds (hi s hs))).comp_hasDerivAt s h1
        rw [fderivWithin_eq_pair, split_unsplit, h2, pair_A_self ht] at h4
        exact h4.deriv
      · exfalso
        have : grad (d := k + 1) σ (P.Gl (w, s)) = 0 := by
          ext <;> simp [grad, fderivWithin_zero_of_not_differentiableWithinAt hdiff]
        rw [← h2, this] at ht
        simp [Timelike] at ht
    have hgrow : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, s ≤ t → t - s ≤ f t - f s := by
      intro s hs t ht hst
      have hsub : uIcc s t ⊆ Ioo 0 1 := by
        rw [uIcc_of_le hst]; exact fun r hr => ⟨hs.1.trans_le hr.1, hr.2.trans_lt ht.2⟩
      have h2 := (hmono.mono hsub).intervalIntegral_deriv_mem_uIcc
      have h3 : ∫ x in s..t, deriv f x = t - s := by
        have : ∫ x in s..t, deriv f x = ∫ x in s..t, (1 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          have h4 := (ae_restrict_iff' measurableSet_Ioo).1 hder
          filter_upwards [h4] with r hr hr'
          exact hr (hsub (uIoc_subset_uIcc hr'))
        rw [this]; simp
      have h5 : f s ≤ f t := hmono hs ht hst
      rw [h3, uIcc_of_le (by linarith)] at h2
      exact h2.2
    intro s hs
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun e he => ?_
      set t := max s (1 - e) with ht
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans_le (le_max_left _ _), max_lt hs.2 (by linarith)⟩
      have := hgrow s hs t ht' (le_max_left _ _)
      have h2 := (h01 t ht').2
      have h3 := le_max_right s (1 - e)
      show f s ≤ s + e
      linarith
    · refine le_of_forall_pos_le_add fun e he => ?_
      set t := min s e with ht
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hs.1 he, (min_le_left _ _).trans_lt hs.2⟩
      have := hgrow t ht' s hs (min_le_left _ _)
      have h2 := (h01 t ht').1
      have h3 := min_le_right s e
      show s ≤ f s + e
      linarith
  -- transfer by the map of the trajectories, which preserves null sets
  have h2 : ∀ᵐ z ∂((lab k).prod (volume.restrict (Ioo (0 : ℝ) 1))),
      (Fin.cons z.2 z.1 : Sp k) ∈ Dm k → σ (P.Gl z) = (1 + P.G (P.Gl z)) / 2 := by
    -- the good set contains a product of a set of full measure
    have h3 : ∀ᵐ z ∂((lab k).prod (volume.restrict (Ioo (0 : ℝ) 1))),
        ∀ s ∈ Ioo (0 : ℝ) 1, σ (P.Gl (z.1, s)) = s :=
      Measure.quasiMeasurePreserving_fst.ae h1
    filter_upwards [h3] with z hz hzD
    have hs : z.2 ∈ Ioo (0 : ℝ) 1 := by simpa using hzD.2.1
    have := hz z.2 hs
    unfold Gl at *
    rw [P.Gm_eq hzD] at *
    rw [this, P.G_Ga' hzD]; simp
  set N : Set (Sp k) := {x | x ∈ Dm k ∧ σ (P.Ga' x) ≠ (1 + P.G (P.Ga' x)) / 2} with hN
  have hN0 : volume N = 0 := by
    have h4 : ∀ᵐ x ∂(volume.restrict (Dm k)), x ∈ Dm k → σ (P.Ga' x) = (1 + P.G (P.Ga' x)) / 2 := by
      -- `cons` is a measurable equivalence
      have hme := (MeasurableEquiv.prodComm (α := Fin (k + 1) → ℝ) (β := ℝ)).trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1 + 1) => ℝ) 0).symm
      rw [← map_cons hk]
      have he : (fun z : (Fin (k + 1) → ℝ) × ℝ => (Fin.cons z.2 z.1 : Sp k)) =
          ((MeasurableEquiv.prodComm (α := Fin (k + 1) → ℝ) (β := ℝ)).trans
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1 + 1) => ℝ) 0).symm) := by
        funext z i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm]
        · simp [MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm]
      rw [he, (MeasurableEquiv.measurableEmbedding _).ae_map_iff, ← he]
      filter_upwards [h2] with z hz hzD
      have := hz hzD
      unfold Gl at this
      rwa [P.Gm_eq hzD] at this
    have h5 := (ae_restrict_iff' measurableSet_Dm).1 h4
    rw [ae_iff] at h5
    refine measure_mono_null (fun x hx => ?_) h5
    simp only [mem_ofPred_eq, Classical.not_imp]
    exact ⟨hx.1, hx.1, hx.2⟩
  have hdiff : DifferentiableOn ℝ P.Ga' N := by
    obtain ⟨C, -, h⟩ := P.Ga'_deriv
    intro x hx
    obtain ⟨M, hM, -⟩ := h x hx.1
    exact hM.differentiableAt.differentiableWithinAt
  have h6 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff hN0
  rw [← restrict_Dm hk]
  refine (ae_restrict_iff' measurableSet_Dm).2 ?_
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) h6
  simp only [mem_ofPred_eq, Classical.not_imp] at hy
  obtain ⟨x, hx, e⟩ := P.Ga'_surj hy.1
  exact ⟨x, ⟨hx, by rw [e]; exact hy.2⟩, e⟩

end Prof
end EntropicTime.Threshold
