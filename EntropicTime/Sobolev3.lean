module

public import Mathlib
public import EntropicTime.Sobolev2

/-!
# The one-sided estimates (Lemma 8.6 and Lemma 8.7 on the flat slab)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EntropicTime.Sobolev

variable {d : ℕ}

/-- The weight `ζ(t) = t`. -/
lemma isWeight_id : RisingSun.IsWeight 0 1 1 1 (id : ℝ → ℝ) :=
  ⟨monotone_id.monotoneOn _, rfl, fun _ h => h.1, fun _ h => h.2, fun t _ v _ _ => by simp⟩

/-- The properties of the representative used in the proof. -/
structure IsReg (s : (Fin (d + 1) → ℝ) → ℝ) : Prop where
  global : IsGlobal s
  measurable : Measurable s
  periodic : PeriodicSpace s
  fiber : ∀ y : Fin d → ℝ, RisingSun.IsFiber 0 1 fun t => s (pt t y)

lemma isReg_reg {u : (Fin (d + 1) → ℝ) → ℝ} (hu : IsIsotone u) (hp : Periodic u) : IsReg (reg u) :=
  ⟨isGlobal_reg hu, measurable_reg hu, periodicSpace_reg hp, isFiber_reg hu⟩

section OneSide
variable {s : (Fin (d + 1) → ℝ) → ℝ} (hs : IsReg s)
include hs

lemma setE_fiber {l : ℝ} (hl : 0 < l) (y : Fin d → ℝ) :
    (fun t => pt t y) ⁻¹' setE s l = RisingSun.E 0 1 (fun t => s (pt t y)) id 1 l := by
  ext t
  rw [RisingSun.mem_E_iff (hs.fiber y) one_pos hl]
  simp only [mem_preimage, setE, mem_ofPred_eq, pt_add, pt_zero, id]
  rfl

lemma ae_fiber_deriv : ∀ᵐ y : Fin d → ℝ, ∀ᵐ t : ℝ,
    HasDerivAt (fun t => s (pt t y)) (fderiv ℝ s (pt t y) (e₀ d)) t := by
  filter_upwards [ae_fiber_of_ae hs.global.ae_differentiableAt] with y hy
  filter_upwards [hy] with t ht
  exact ht.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pt t y)

lemma wslope_fiber : ∀ᵐ y : Fin d → ℝ, ∀ᵐ t : ℝ,
    RisingSun.g (hs.fiber y) id t = wslope s (pt t y) := by
  filter_upwards [ae_fiber_deriv hs] with y hy
  filter_upwards [hy, RisingSun.g_ae_eq (hs.fiber y) id] with t h1 h2
  rw [h2, h1.deriv]; rfl

/-- The rising sun lemma on almost every fiber, with the singular part. -/
lemma sun_fiber : ∀ᵐ y : Fin d → ℝ, ∀ δ l : ℝ, 0 < δ → δ ≤ 1 / 2 → max (1 / δ) 2 < l →
    (RisingSun.eta (hs.fiber y) id).singularPart volume univ +
      ∫⁻ t in (fun t => pt t y) ⁻¹' setE s l, ENNReal.ofReal (wslope s (pt t y)) ≤
      ENNReal.ofReal l * volume ((fun t => pt t y) ⁻¹' setE s ((1 - δ) * l)) := by
  filter_upwards [wslope_fiber hs] with y hy δ l hδ hδ' hl
  have hl0 : 0 < l := by linarith [(le_max_right (1 / δ) 2).trans_lt hl]
  have h := RisingSun.rising_sun (hs.fiber y) isWeight_id one_pos (C := 0) (J := fun _ => 1)
    (fun _ _ => one_pos) (fun _ _ _ _ => by simp) hδ hδ' (l := l) (by simpa using hl)
  rw [setE_fiber hs hl0, setE_fiber hs (mul_pos (by linarith) hl0)]
  simp only [ENNReal.ofReal_one, lintegral_one, mul_one, zero_div, Real.exp_zero, one_mul,
    Measure.restrict_apply_univ] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hy] with t ht
  rw [ht]

lemma measurableSet_setE' {l : ℝ} (hl : 0 < l) : MeasurableSet (setE s l) :=
  measurableSet_setE hs.measurable hs.fiber hl

omit hs in
/-- Integrals over a subset of the open slab, by fibers. -/
lemma setLIntegral_box {f : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f)
    {E : Set (Fin (d + 1) → ℝ)} (hE : MeasurableSet E) (hE' : E ⊆ openSlab d) :
    ∫⁻ x in E, f x ∂(volume.restrict (box d)) =
      ∫⁻ y in Icc (0 : Fin d → ℝ) 1, ∫⁻ t in (fun t => pt t y) ⁻¹' E, f (pt t y) := by
  rw [← lintegral_indicator hE, lintegral_box (hf.indicator hE)]
  refine lintegral_congr fun y => ?_
  have hm : MeasurableSet ((fun t => pt t y) ⁻¹' E) := (continuous_pt y).measurable hE
  have h1 : ∀ t, E.indicator f (pt t y) = ((fun t => pt t y) ⁻¹' E).indicator (fun t => f (pt t y)) t :=
    fun t => rfl
  simp_rw [h1]
  rw [lintegral_indicator hm, Measure.restrict_restrict hm, inter_eq_left.2]
  intro t ht
  have := hE' ht
  exact ⟨this.1.le, this.2.le⟩

/-- The rising sun inequality integrated over the base. -/
lemma sun_box {δ l : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hl : max (1 / δ) 2 < l) :
    ∫⁻ y in Icc (0 : Fin d → ℝ) 1, (RisingSun.eta (hs.fiber y) id).singularPart volume univ ≤
        ENNReal.ofReal l * volume.restrict (box d) (setE s ((1 - δ) * l)) ∧
      ∫⁻ x in setE s l, ENNReal.ofReal (wslope s x) ∂(volume.restrict (box d)) ≤
        ENNReal.ofReal l * volume.restrict (box d) (setE s ((1 - δ) * l)) := by
  have hl0 : 0 < l := by linarith [(le_max_right (1 / δ) 2).trans_lt hl]
  have hl1 : 0 < (1 - δ) * l := mul_pos (by linarith) hl0
  have hv : volume.restrict (box d) (setE s ((1 - δ) * l)) =
      ∫⁻ y in Icc (0 : Fin d → ℝ) 1, volume ((fun t => pt t y) ⁻¹' setE s ((1 - δ) * l)) := by
    have := setLIntegral_box (f := fun _ => 1) measurable_const (measurableSet_setE' hs hl1)
      fun x hx => hx.1
    simpa using this
  rw [hv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    setLIntegral_box (measurable_wslope s).ennreal_ofReal (measurableSet_setE' hs hl0)
      fun x hx => hx.1]
  constructor
  · refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [sun_fiber hs] with y hy
    exact le_self_add.trans (hy δ l hδ hδ' hl)
  · refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [sun_fiber hs] with y hy
    exact le_add_self.trans (hy δ l hδ hδ' hl)

/-- The vertical variation is at most `1` on almost every fiber. -/
lemma fiber_mass_le : ∀ᵐ y : Fin d → ℝ,
    ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (fderiv ℝ s (pt t y) (e₀ d)) ≤ 1 := by
  filter_upwards [ae_fiber_deriv hs] with y hy
  rw [← restrict_Ioo_eq_restrict_Icc]
  refine le_trans (le_of_eq (lintegral_congr_ae (ae_restrict_of_ae ?_)))
    (lintegral_deriv_le_one (((hs.global.monotone_fiber y)).monotoneOn _)
      fun t _ => hs.global.mem_Icc _)
  filter_upwards [hy] with t ht
  rw [ht.deriv]

lemma lintegral_slope_le :
    ∫⁻ x in box d, ENNReal.ofReal (fderiv ℝ s x (e₀ d)) ≤ 1 := by
  rw [lintegral_box (measurable_fderiv_apply_const ℝ s _).ennreal_ofReal]
  calc _ ≤ ∫⁻ _ in Icc (0 : Fin d → ℝ) 1, (1 : ℝ≥0∞) :=
        lintegral_mono_ae (ae_restrict_of_ae (fiber_mass_le hs))
    _ = 1 := by simp [Real.volume_Icc_pi]

/-- `g ≤ F` almost everywhere (last claim of Lemma 8.6). -/
lemma wslope_le_quot : ∀ᵐ x ∂(volume.restrict (box d)),
    ENNReal.ofReal (wslope s x) ≤ quot s x := by
  filter_upwards [ae_box (hs.global.ae_differentiableAt.mono fun x h _ => h)] with x hx
  by_contra! hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  set l := c.toReal
  have hct : c ≠ ⊤ := (hc2.trans_le le_top).ne
  have hc0 : 0 < c := bot_le.trans_lt hc1
  have hl : 0 < l := ENNReal.toReal_pos hc0.ne' hct
  have hcl : ENNReal.ofReal l = c := ENNReal.ofReal_toReal hct
  have hnot : x ∉ setE s l := by
    rw [← superlevel_quot hs.fiber hl]
    simp only [Absorption.superlevel, mem_ofPred_eq, not_lt, hcl]
    exact hc1.le
  rw [← hcl, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl.le] at hc2
  have h1 : HasDerivAt (fun r : ℝ => x + (r * x 0) • e₀ d) (x 0 • e₀ d) 0 := by
    have := ((hasDerivAt_mul_const (x := (0 : ℝ)) (x 0)).smul_const (e₀ d)).const_add x
    simpa using this
  have h2 : HasDerivAt (fun r : ℝ => s (x + (r * x 0) • e₀ d)) (wslope s x) 0 := by
    have h3 : HasFDerivAt s (fderiv ℝ s x) (x + ((0 : ℝ) * x 0) • e₀ d) := by
      simpa using hx.2.hasFDerivAt
    have := h3.comp_hasDerivAt (0 : ℝ) h1
    rwa [map_smul] at this
  have h4 := (hasDerivAt_iff_tendsto_slope_zero.1 h2).mono_left
    (nhdsWithin_mono _ fun h (hh : h ∈ Ioi (0 : ℝ)) => ne_of_gt hh)
  refine absurd (le_of_tendsto h4 ?_) (not_le.2 hc2)
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with r hr
  simp only [zero_add, zero_mul, zero_smul, add_zero, smul_eq_mul]
  rw [inv_mul_eq_div, div_le_iff₀ hr.1]
  by_contra! hcon
  exact hnot ⟨hx.1, r, ⟨hr.1, hr.2.le⟩, hcon⟩

variable {ρ : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ}

omit hs in
lemma wslope_pos (hcr : IsCritical ρ s) : ∀ᵐ x ∂(volume.restrict (box d)),
    x ∈ openSlab d ∧ 0 < fderiv ℝ s x (e₀ d) ∧ 0 < wslope s x := by
  filter_upwards [hcr.timelike, ae_box_interior] with x h1 h2
  have := h1.fst_pos
  rw [grad_eq s h2.2] at this
  exact ⟨h2.2, this, mul_pos h2.2.1 this⟩

lemma lintegral_wslope_le (hcr : IsCritical ρ s) :
    ∫⁻ x in box d, ENNReal.ofReal (wslope s x) ≤ 1 := by
  refine le_trans (lintegral_mono_ae ?_) (lintegral_slope_le hs)
  filter_upwards [wslope_pos hcr] with x hx
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hx.2.1.le hx.1.2.le)

lemma integrable_wslope (hcr : IsCritical ρ s) :
    Integrable (wslope s) (volume.restrict (box d)) := by
  refine ⟨(measurable_wslope s).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((wslope_pos hcr).mono fun x hx => hx.2.2.le)]
  exact (lintegral_wslope_le hs hcr).trans_lt ENNReal.one_lt_top

/-- **No singular part, one-sided form.** For almost every `y`, the measure `t ν_y` has no singular
part, where `ν_y` is the distributional derivative of the function on the fiber. -/
theorem singularPart_zero (hρ : Measurable ρ) (hb : HasBounds ρ m M) (hcr : IsCritical ρ s) :
    ∀ᵐ y ∂(volume.restrict (Icc (0 : Fin d → ℝ) 1)),
      (RisingSun.eta (hs.fiber y) id).singularPart volume univ = 0 := by
  set μ := volume.restrict (box d)
  have hv := variation hb hs.measurable hs.global hs.periodic hcr hs.fiber
  have hg0 : ∀ᵐ x ∂μ, 0 < wslope s x := (wslope_pos hcr).mono fun x hx => hx.2.2
  set K := ENNReal.ofReal (1 + M / m)
  -- the bound at the level `n + 3`
  let h : ℕ → (Fin d → ℝ) → ℝ≥0∞ := fun n y =>
    ENNReal.ofReal (n + 3) * volume ((fun t => pt t y) ⁻¹' setE s ((1 - 1 / 2) * (n + 3)))
  have hlev : ∀ n : ℕ, (0 : ℝ) < (1 - 1 / 2) * (n + 3) := fun n => by positivity
  have hlt : ∀ n : ℕ, max (1 / (1 / 2 : ℝ)) 2 < n + 3 := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [max_lt_iff]; constructor <;> norm_num <;> linarith
  have hh : ∀ n, ∫⁻ y in Icc (0 : Fin d → ℝ) 1, h n y =
      ENNReal.ofReal (n + 3) * μ (setE s ((1 - 1 / 2) * (n + 3))) := fun n => by
    have := setLIntegral_box (f := fun _ => 1) measurable_const (measurableSet_setE' hs (hlev n))
      fun x hx => hx.1
    simp only [lintegral_one, Measure.restrict_apply_univ] at this
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← this]
  have hhm : ∀ n, Measurable (h n) := fun n => by
    refine Measurable.const_mul ?_ _
    have := measurable_measure_prodMk_right (μ := (volume : Measure ℝ))
      (measurable_pt (measurableSet_setE' hs (hlev n)))
    exact this
  have hbound : ∀ n : ℕ, ∫⁻ y in Icc (0 : Fin d → ℝ) 1, h n y ≤
      K * 8 * ∫⁻ x in {x | ((n : ℝ) + 3) / 8 < wslope s x}, ENNReal.ofReal (wslope s x) ∂μ := by
    intro n
    have h1 := Absorption.volume_superlevel_le hρ (measurable_wslope s) (measurable_quot hs.measurable)
      hb.pos hb.le hb.bounds hg0 hv (hlev n)
    rw [superlevel_quot hs.fiber (hlev n)] at h1
    rw [hh n]
    have e : (1 - 1 / 2) * ((n : ℝ) + 3) / 4 = (n + 3) / 8 := by ring
    rw [e] at h1
    set S := {x | ((n : ℝ) + 3) / 8 < wslope s x}
    have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_wslope s)
    calc _ ≤ ENNReal.ofReal (n + 3) * (K * μ S) := by gcongr
      _ = K * 8 * (ENNReal.ofReal ((n + 3) / 8) * μ S) := by
          have : ENNReal.ofReal ((n : ℝ) + 3) = 8 * ENNReal.ofReal ((n + 3) / 8) := by
            rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
          rw [this]; ring
      _ ≤ _ := by
          gcongr
          rw [← setLIntegral_const]
          exact setLIntegral_mono' hS fun x hx => ENNReal.ofReal_le_ofReal (le_of_lt hx)
  have hfin : ∫⁻ x, ENNReal.ofReal (wslope s x) ∂μ ≠ ⊤ :=
    ((lintegral_wslope_le hs hcr).trans_lt ENNReal.one_lt_top).ne
  have htend : Tendsto (fun n : ℕ => K * 8 *
      ∫⁻ x in {x | ((n : ℝ) + 3) / 8 < wslope s x}, ENNReal.ofReal (wslope s x) ∂μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => μ {x | ((n : ℝ) + 3) / 8 < wslope s x}) atTop (𝓝 0) := by
      have h2 : ∀ n : ℕ, μ {x | ((n : ℝ) + 3) / 8 < wslope s x} ≤
          (∫⁻ x, ENNReal.ofReal (wslope s x) ∂μ) / ENNReal.ofReal ((n + 3) / 8) := fun n => by
        have h3 := meas_ge_le_lintegral_div (μ := μ)
          (measurable_wslope s).ennreal_ofReal.aemeasurable
          (ε := ENNReal.ofReal (((n : ℝ) + 3) / 8))
          (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity) ENNReal.ofReal_ne_top
        refine (measure_mono fun x hx => ?_).trans h3
        exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) h2
      have h6 : Tendsto (fun n : ℕ => ENNReal.ofReal (((n : ℝ) + 3) / 8)) atTop (𝓝 ⊤) :=
        ENNReal.tendsto_ofReal_atTop.comp ((tendsto_atTop_add_const_right _ _
          tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num))
      have h7 := ENNReal.Tendsto.const_div (a := ∫⁻ x, ENNReal.ofReal (wslope s x) ∂μ) h6
        (Or.inr hfin)
      simpa using h7
    have h4 := tendsto_setLIntegral_zero hfin h1
    have h5 := ENNReal.Tendsto.const_mul (a := K * 8) h4 (Or.inr (by finiteness))
    simpa using h5
  have hlim : ∫⁻ y in Icc (0 : Fin d → ℝ) 1, liminf (fun n => h n y) atTop = 0 := by
    refine le_antisymm ((lintegral_liminf_le hhm).trans ?_) bot_le
    refine (liminf_le_liminf (Eventually.of_forall hbound)).trans htend.liminf_eq.le
  rw [lintegral_eq_zero_iff (.liminf hhm)] at hlim
  filter_upwards [hlim, ae_restrict_of_ae (sun_fiber hs)] with y h1 h2
  refine le_antisymm ?_ bot_le
  rw [← show liminf (fun n => h n y) atTop = 0 from h1]
  refine le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
  exact le_self_add.trans (h2 (1 / 2) (n + 3) (by norm_num) le_rfl (hlt n))

end OneSide

end EntropicTime.Sobolev
