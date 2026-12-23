module

public import Mathlib
public import EntropicTime.ThresholdIso

/-!
# The density and the foliation
-/

@[expose] public section

open Real Set Filter Topology SmoothFlow MeasureTheory
open scoped ContDiff ENNReal

namespace EntropicTime.Threshold
variable {k : ℕ}

/-! ### Null sets -/

lemma null_coord (i : Fin (k + 1 + 1)) (c : ℝ) : volume {x : Sp k | x i = c} = 0 := by
  have := Measure.pi_hyperplane (fun _ : Fin (k + 1 + 1) => (volume : Measure ℝ)) i c
  rwa [← volume_pi] at this

lemma ae_ne_coord (i : Fin (k + 1 + 1)) (c : ℝ) : ∀ᵐ x : Sp k, x i ≠ c := by
  rw [ae_iff]; simpa using null_coord i c

lemma ae_Oo (hk : 1 ≤ k) : ∀ᵐ x : Sp k, x ∈ Oo k := by
  have j : Fin k := ⟨0, hk⟩
  filter_upwards [ae_ne_coord (k := k) j.succ.succ (1 / 2)] with x hx
  have h1 : 0 < (x j.succ.succ - 1 / 2) ^ 2 := by
    have : x j.succ.succ - 1 / 2 ≠ 0 := sub_ne_zero.2 hx
    positivity
  exact h1.trans_le (Finset.single_le_sum (f := fun j : Fin k => (x j.succ.succ - 1 / 2) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

lemma mem_box_iff (x : Sp k) : x ∈ box (k + 1) ↔ ∀ i, x i ∈ Icc (0 : ℝ) 1 := by
  unfold box
  simp only [mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, forall_and]

/-- Almost every point of the box is interior, and outside the axis. -/
lemma ae_box (hk : 1 ≤ k) : ∀ᵐ x ∂(volume.restrict (box (k + 1))),
    x ∈ Oo k ∧ ∀ i, x i ∈ Ioo (0 : ℝ) 1 := by
  have hm : MeasurableSet (box (k + 1)) := measurableSet_Icc
  rw [ae_restrict_iff' hm]
  filter_upwards [ae_Oo hk, ae_all_iff.2 fun i => ae_ne_coord (k := k) i 0,
    ae_all_iff.2 fun i => ae_ne_coord (k := k) i 1] with x h1 h2 h3 h4
  rw [mem_box_iff] at h4
  exact ⟨h1, fun i => ⟨lt_of_le_of_ne (h4 i).1 (Ne.symm (h2 i)), lt_of_le_of_ne (h4 i).2 (h3 i)⟩⟩

lemma Dm_subset_box : Dm k ⊆ box (k + 1) := fun x hx => by
  rw [mem_box_iff]
  exact Fin.cases (Ioo_subset_Icc_self hx.2.1) hx.2.2

lemma restrict_Dm (hk : 1 ≤ k) : (volume : Measure (Sp k)).restrict (Dm k) =
    volume.restrict (box (k + 1)) := by
  refine Measure.restrict_congr_set ?_
  have h := (ae_restrict_iff' (μ := (volume : Measure (Sp k))) (s := box (k + 1)) measurableSet_Icc).1
    (ae_box hk)
  filter_upwards [h] with x hx
  refine ⟨fun h => Dm_subset_box h, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := hx h
  exact ⟨h1, h2 0, fun i => Ioo_subset_Icc_self (h2 i.succ)⟩

lemma volume_box : volume (box (k + 1) : Set (Sp k)) = 1 := by
  unfold box
  rw [Real.volume_Icc_pi]; simp

namespace Prof
variable (P : Prof k)

open Classical in
/-- The map of the trajectories, extended by zero. -/
noncomputable def Gm (x : Sp k) : Sp k := if x ∈ Dm k then P.Ga' x else 0

lemma Gm_eq {x : Sp k} (hx : x ∈ Dm k) : P.Gm x = P.Ga' x := by simp [Gm, hx]

lemma measurable_Gm : Measurable P.Gm := by
  obtain ⟨C, -, h⟩ := P.Ga'_deriv
  have hc : ContinuousOn P.Ga' (Dm k) := fun x hx => by
    obtain ⟨M, hM, -⟩ := h x hx; exact hM.continuousAt.continuousWithinAt
  classical
  have h1 : Measurable ((Dm k).piecewise P.Ga' (fun _ => 0)) := by
    refine measurable_of_restrict_of_restrict_compl measurableSet_Dm ?_ ?_
    · rw [domRestrict_piecewise]; exact hc.domRestrict.measurable
    · rw [domRestrict_piecewise_compl]; exact measurable_const.comp measurable_subtype_coe
  convert h1 using 1
  funext x; unfold Gm Set.piecewise; congr

/-- The measure carried by the trajectories. -/
noncomputable def mu : Measure (Sp k) := Measure.map P.Gm (volume.restrict (Dm k))

/-- **The measure is comparable to the volume.** -/
theorem mu_bounds : ∃ C : ℝ, 0 < C ∧ ∀ E, MeasurableSet E →
    P.mu E ≤ ENNReal.ofReal C * volume.restrict (Dm k) E ∧
      volume.restrict (Dm k) E ≤ ENNReal.ofReal C * P.mu E := by
  obtain ⟨C, hC, h⟩ := P.Ga'_deriv
  choose! M hM h1 h2 using h
  refine ⟨C, hC, fun E hE => ?_⟩
  set S := Dm k ∩ P.Gm ⁻¹' E with hS
  have hSm : MeasurableSet S := measurableSet_Dm.inter (P.measurable_Gm hE)
  have hmu : P.mu E = volume S := by
    unfold mu
    rw [Measure.map_apply P.measurable_Gm hE, Measure.restrict_apply (P.measurable_Gm hE), inter_comm]
  have him : P.Ga' '' S = E ∩ Dm k := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, P.Ga'_mem hx.1⟩
      have : P.Gm x ∈ E := hx.2
      rwa [P.Gm_eq hx.1] at this
    · rintro ⟨hy, hy'⟩
      obtain ⟨x, hx, e⟩ := P.Ga'_surj hy'
      exact ⟨x, ⟨hx, by show P.Gm x ∈ E; rwa [P.Gm_eq hx, e]⟩, e⟩
  have hcv := lintegral_abs_det_fderiv_eq_addHaar_image (μ := (volume : Measure (Sp k))) hSm
    (f := P.Ga') (f' := M) (fun x hx => (hM x hx.1).hasFDerivWithinAt)
    (P.Ga'_inj.mono inter_subset_left)
  rw [him] at hcv
  rw [Measure.restrict_apply hE, ← hcv, hmu]
  constructor
  · calc volume S = ENNReal.ofReal C * (ENNReal.ofReal C⁻¹ * volume S) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le, mul_inv_cancel₀ hC.ne']; simp
      _ ≤ _ := by
          gcongr
          rw [← setLIntegral_const]
          exact setLIntegral_mono' hSm fun x hx => ENNReal.ofReal_le_ofReal (h1 x hx.1)
  · rw [← setLIntegral_const]
    exact setLIntegral_mono' hSm fun x hx => ENNReal.ofReal_le_ofReal (h2 x hx.1)

/-- **The density of the example**: a periodic density with two positive bounds. -/
theorem exists_density (hk : 1 ≤ k) : ∃ (ρ : Sp k → ℝ) (c C : ℝ), 0 < c ∧ c ≤ C ∧ Measurable ρ ∧
    Periodic ρ ∧ (∀ x, c ≤ ρ x ∧ ρ x ≤ C) ∧ mass ρ = P.mu := by
  obtain ⟨C, hC, h⟩ := P.mu_bounds
  set ν := (volume : Measure (Sp k)).restrict (Dm k) with hν
  have hνfin : IsFiniteMeasure ν := by
    rw [hν, restrict_Dm hk]; exact ⟨by simp [volume_box]⟩
  have hmfin : IsFiniteMeasure P.mu := ⟨by
    refine (h univ MeasurableSet.univ).1.trans_lt ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hac : P.mu ≪ ν := Measure.AbsolutelyContinuous.mk fun E hE h0 => by
    have := (h E hE).1; rw [h0, mul_zero] at this; exact le_antisymm this bot_le
  set r := P.mu.rnDeriv ν with hr
  have hrm : Measurable r := Measure.measurable_rnDeriv _ _
  have hμ : ν.withDensity r = P.mu := Measure.withDensity_rnDeriv_eq _ _ hac
  have hup : r ≤ᵐ[ν] fun _ => ENNReal.ofReal C := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hrm fun s hs _ => ?_
    rw [← withDensity_apply _ hs, hμ, setLIntegral_const]
    exact (h s hs).1
  have hlow : (fun _ => ENNReal.ofReal C⁻¹) ≤ᵐ[ν] r := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun s hs _ => ?_
    rw [← withDensity_apply r hs, hμ, setLIntegral_const]
    calc _ ≤ ENNReal.ofReal C⁻¹ * (ENNReal.ofReal C * P.mu s) := by gcongr; exact (h s hs).2
      _ = P.mu s := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hC.ne']; simp
  have hCC : C⁻¹ ≤ C := by
    have h0 : ν univ ≠ 0 := by rw [hν, restrict_Dm hk]; simp [volume_box]
    have : ∃ᵐ x ∂ν, True := by
      rw [frequently_true_iff_neBot]; exact ae_neBot.2 fun h => h0 (by rw [h]; simp)
    obtain ⟨x, -, h1, h2⟩ := (this.and_eventually (hlow.and hup)).exists
    exact (ENNReal.ofReal_le_ofReal_iff hC.le).1 (h1.trans h2)
  refine ⟨fun x => max C⁻¹ (min C (r (fr x)).toReal), C⁻¹, C, by positivity, hCC, ?_, ?_, ?_, ?_⟩
  · exact measurable_const.max (measurable_const.min (hrm.comp measurable_fr).ennreal_toReal)
  · intro x _ n
    simp only [fr_add]
  · exact fun x => ⟨le_max_left _ _, max_le hCC (min_le_left _ _)⟩
  · unfold mass
    rw [← hμ, hν, restrict_Dm hk]
    rw [hν, restrict_Dm hk] at hup hlow
    refine withDensity_congr_ae ?_
    filter_upwards [hup, hlow, ae_box hk] with x h1 h2 h3
    rw [fr_eq fun i => Ioo_subset_Ico_self (h3.2 i.succ)]
    have hfin : r x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
    have h1' : (r x).toReal ≤ C := ENNReal.toReal_le_of_le_ofReal hC.le h1
    have h2' : C⁻¹ ≤ (r x).toReal := (ENNReal.ofReal_le_iff_le_toReal hfin).1 h2
    rw [min_eq_right h1', max_eq_right h2', ENNReal.ofReal_toReal hfin]

/-! ### The foliation -/

/-- The label space: the bottom face, with the normalized volume. -/
noncomputable def lab (k : ℕ) : Measure (Fin (k + 1) → ℝ) := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure (lab k) := ⟨by simp [lab, Real.volume_Icc_pi]⟩

/-- The trajectories, with labels. -/
noncomputable def Gl (z : (Fin (k + 1) → ℝ) × ℝ) : Sp k := P.Gm (Fin.cons z.2 z.1)

lemma mp_cons : MeasurePreserving (fun z : (Fin (k + 1) → ℝ) × ℝ => (Fin.cons z.2 z.1 : Sp k))
    (volume.prod volume) volume := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1 + 1) => ℝ) 0).symm
  have h2 : MeasurePreserving (Prod.swap : (Fin (k + 1) → ℝ) × ℝ → ℝ × (Fin (k + 1) → ℝ))
    (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
  have := h1.comp h2
  convert this using 1
  funext z i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [MeasurableEquiv.piFinSuccAbove]
  · simp [MeasurableEquiv.piFinSuccAbove]

lemma map_cons (hk : 1 ≤ k) : Measure.map (fun z : (Fin (k + 1) → ℝ) × ℝ => (Fin.cons z.2 z.1 : Sp k))
    ((lab k).prod (volume.restrict (Ioo (0 : ℝ) 1))) = volume.restrict (Dm k) := by
  have hE : MeasurableSet {x : Sp k | x 0 ∈ Ioo (0 : ℝ) 1 ∧ ∀ i : Fin (k + 1), x i.succ ∈ Icc (0 : ℝ) 1} := by
    have : {x : Sp k | x 0 ∈ Ioo (0 : ℝ) 1 ∧ ∀ i : Fin (k + 1), x i.succ ∈ Icc (0 : ℝ) 1} =
      ((fun x : Sp k => x 0) ⁻¹' Ioo (0 : ℝ) 1 ∩
      ⋂ i : Fin (k + 1), (fun x : Sp k => x i.succ) ⁻¹' Icc (0 : ℝ) 1) := by
      ext x; simp
    rw [this]
    exact (measurable_pi_apply _ measurableSet_Ioo).inter
      (MeasurableSet.iInter fun i => measurable_pi_apply _ measurableSet_Icc)
  have h1 := (mp_cons (k := k)).restrict_preimage hE
  have h2 : (fun z : (Fin (k + 1) → ℝ) × ℝ => (Fin.cons z.2 z.1 : Sp k)) ⁻¹'
      {x : Sp k | x 0 ∈ Ioo (0 : ℝ) 1 ∧ ∀ i : Fin (k + 1), x i.succ ∈ Icc (0 : ℝ) 1} =
      Icc 0 1 ×ˢ Ioo (0 : ℝ) 1 := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, Fin.cons_zero, Fin.cons_succ, mem_prod, mem_Icc, Pi.le_def,
      Pi.zero_apply, Pi.one_apply, forall_and]
    tauto
  rw [h2, ← Measure.prod_restrict] at h1
  unfold lab
  rw [h1.map_eq]
  refine Measure.restrict_congr_set ?_
  filter_upwards [ae_Oo hk] with x hx
  exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

lemma measurable_pp : Measurable P.pp := by
  suffices h : Measurable fun x => comps (fderiv ℝ P.G x) from h.const_smul (1 / 2 : ℝ)
  unfold comps
  refine (measurable_fderiv_apply_const ℝ P.G _).prodMk ?_
  have h2 : Measurable fun x => fun i : Fin (k + 1) => fderiv ℝ P.G x (Pi.single i.succ 1) :=
    measurable_pi_iff.2 fun i => measurable_fderiv_apply_const ℝ P.G _
  exact (PiLp.continuous_toLp 2 _).measurable.comp h2

/-- **The measure is foliated by the trajectories.** -/
theorem foliated (hk : 1 ≤ k) : IsFoliated (d := k + 1) P.mu P.pp (lab k) P.Gl := by
  have hms : Measurable fun z : (Fin (k + 1) → ℝ) × ℝ => (Fin.cons z.2 z.1 : Sp k) :=
    (mp_cons (k := k)).measurable
  -- almost every label is outside the axis
  have hae : ∀ᵐ w ∂(lab k), ∀ s ∈ Ioo (0 : ℝ) 1, (Fin.cons s w : Sp k) ∈ Dm k := by
    have h1 : ∀ᵐ z ∂((lab k).prod (volume.restrict (Ioo (0 : ℝ) 1))), (Fin.cons z.2 z.1 : Sp k) ∈ Dm k := by
      have := ae_restrict_mem (μ := (volume : Measure (Sp k))) (measurableSet_Dm (k := k))
      rw [← map_cons hk] at this
      exact ae_of_ae_map hms.aemeasurable this
    have h2 := Measure.ae_ae_of_ae_prod h1
    filter_upwards [h2] with w hw
    have hne : (volume.restrict (Ioo (0 : ℝ) 1)) ≠ 0 := by
      intro h; have := congrArg (fun m => m univ) h; simp at this
    have : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := ae_neBot.2 hne
    obtain ⟨s₀, h3⟩ := hw.exists
    intro s hs
    refine ⟨?_, by simpa using hs, fun i => by simpa using h3.2.2 i⟩
    have e : (Fin.cons s w : Sp k) = ti s (Fin.cons s₀ w) := by
      funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [e]; exact ti_mem.2 h3.1
  have hform : ∀ w : Fin (k + 1) → ℝ, (∀ s ∈ Ioo (0 : ℝ) 1, (Fin.cons s w : Sp k) ∈ Dm k) →
      ∀ s ∈ Ioo (0 : ℝ) 1, P.Gl (w, s) = P.tj (Fin.cons (1 / 2) w) s := by
    intro w h s hs
    unfold Gl
    rw [P.Gm_eq (h s hs)]
    unfold Ga'
    have e : (Fin.cons s w : Sp k) = ti s (Fin.cons (1 / 2) w) := by
      funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
    show P.tj (Fin.cons s w) s = _
    rw [e, P.tj_ti (h (1 / 2) ⟨by norm_num, by norm_num⟩).1 s (Ioo_subset_Icc_self hs)]
  refine ⟨P.measurable_Gm.comp hms, ?_, ?_, ?_, ?_⟩
  · unfold mu
    rw [← map_cons hk, Measure.map_map P.measurable_Gm hms]; rfl
  · filter_upwards [hae] with w hw s hs
    unfold Gl; rw [P.Gm_eq (hw s hs)]
    exact (P.Ga'_mem (hw s hs)).2.1
  · filter_upwards [hae] with w hw s hs s' hs' hss
    rw [hform w hw s hs, hform w hw s' hs']
    exact P.tj_causal (hw (1 / 2) ⟨by norm_num, by norm_num⟩).1 hs.1.le hss hs'.2.le
  · filter_upwards [hae] with w hw
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => ?_)
    have hx := (hw (1 / 2) ⟨by norm_num, by norm_num⟩).1
    have hsol := (P.tj_spec hx).2
    have h1 := hsol.deriv s ⟨hs.1.le, hs.2⟩
    have h2 := sol_left isOpen_Oo P.contDiffOn_XX hsol zero_le_one s ⟨hs.1, hs.2.le⟩
    have h3 : HasDerivAt (P.tj (Fin.cons (1 / 2) w)) (P.XX (P.tj (Fin.cons (1 / 2) w) s)) s := by
      have := h2.union h1
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    rw [hform w hw s hs]
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using hform w hw t ht

end Prof
end EntropicTime.Threshold
