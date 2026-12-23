module

public import Mathlib
public import EntropicTime.Jump8

/-!
# A jump without defect: optimality and flux, for any profile and any weight
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

set_option linter.unusedSectionVars false

namespace EntropicTime.Jump

variable {L c : ℝ}

section
variable {U Ut Ur g gr : ℝ × ℝ → ℝ} (hJ : JumpData L c U Ut Ur g gr) {a : ℝ → ℝ}
  (hw : IsWeight hJ.toStripData a) (e : ℝ)
include hJ hw

/-- On the cut cylinder: `uJ` maximizes the entropy, its entropy is finite, and the maximizer is
unique off the null segment. -/
lemma maximal_cut : (∃ E : ℝ, entropy (massCut L (rhoJ hJ.toStripData a e)) (grad (uJ L U)) = (E : EReal)) ∧
    ∀ σ, IsIsotone (d := 1) σ →
      entropy (massCut L (rhoJ hJ.toStripData a e)) (grad σ) ≤ entropy (massCut L (rhoJ hJ.toStripData a e)) (grad (uJ L U)) ∧
      (entropy (massCut L (rhoJ hJ.toStripData a e)) (grad σ) = entropy (massCut L (rhoJ hJ.toStripData a e)) (grad (uJ L U)) ↔
        ∀ x ∈ cutSlab L, σ x = uJ L U x) := by
  have := isProbabilityMeasure_labels hJ hw
  have hf := foliated hJ hw e
  set μ := massCut L (rhoJ hJ.toStripData a e) with hμ
  set p := (openSlab 1).indicator (grad (uJ L U)) with hp
  have hac : μ ≪ volume.restrict (cutSlab L) := withDensity_absolutelyContinuous _ _
  have hae : ∀ᵐ x ∂μ, x ∈ cutSlab L := hac.ae_le (ae_restrict_mem isOpen_cutSlab.measurableSet)
  have hpg : p =ᵐ[μ] grad (uJ L U) := by
    filter_upwards [hae] with x hx using indicator_of_mem (show x ∈ openSlab 1 from hx.1) _
  have hpm : Measurable p := measurable_grad_indicator _
  have hpx : ∀ x ∈ cutSlab L, p x = cov (Ut (toS x)) (Ur (toS x)) := fun x hx => by
    rw [hp, indicator_of_mem (show x ∈ openSlab 1 from hx.1), grad_cut hJ hx]
  have ht : ∀ᵐ x ∂μ, Timelike (p x) := by
    filter_upwards [hae] with x hx
    rw [hpx x hx]
    exact timelike_cov (hJ.posT _ (toS_mem_strip hx)) (hJ.posU _ (toS_mem_strip hx))
  have hpi : Integrable (fun x => 1 / 2 * Real.log (q (p x))) μ := by
    have hlm : Measurable fun x => 1 / 2 * Real.log (q (p x)) :=
      (Real.measurable_log.comp (continuous_q.measurable.comp hpm)).const_mul _
    refine ⟨hlm.aestronglyMeasurable, ?_⟩
    have hρm : AEMeasurable (fun x => ENNReal.ofReal (rhoJ hJ.toStripData a e x))
        (volume.restrict (cutSlab L)) :=
      (aemeasurable_rhoJ hJ hw e isOpen_cutSlab.measurableSet
        fun x hx => (cutSlab_sub hx).1).ennreal_ofReal
    rw [HasFiniteIntegral, hμ, massCut,
      lintegral_withDensity_eq_lintegral_mul₀ hρm hlm.eNorm.aemeasurable]
    refine lt_of_le_of_lt (setLIntegral_mono' isOpen_cutSlab.measurableSet fun x hx => ?_) hw.log
    rw [Pi.mul_apply, rhoJ_cut hJ hw e hx, hpx x hx, q_cov]
    gcongr
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_nonneg (Real.log (Ut (toS x) * (Ut (toS x) - 2 * Ur (toS x))))]
  have hent : entropy μ (grad (uJ L U)) = entropy μ p := (entropy_congr hpg).symm
  have := hf.isProbabilityMeasure
  refine ⟨⟨_, hent.trans (entropy_eq_integral ht hpi)⟩, fun σ hσ => ?_⟩
  obtain ⟨h1, h2⟩ := hf.calibration hpm ht hpi hσ
  rw [hent]
  refine ⟨h1, fun he => ?_, fun he => ?_⟩
  · exact eq_of_grad_ae hJ hw e hσ ((h2.1 he).trans hpg)
  · refine h2.2 (EventuallyEq.trans ?_ hpg.symm)
    filter_upwards [hae] with x hx
    have h3 : σ =ᶠ[𝓝[slab 1] x] uJ L U :=
      mem_nhdsWithin_of_mem_nhds (mem_of_superset (isOpen_cutSlab.mem_nhds hx) he)
    simp only [grad, h3.fderivWithin_eq (he x hx)]

/-- Agreement on the cut cylinder extends to the closed cylinder off the null segment. -/
lemma eq_off_null {σ : (Fin (1 + 1) → ℝ) → ℝ} (hσ : IsIsotone (d := 1) σ) (hσp : PeriodicL L σ)
    (he : ∀ x ∈ cutSlab L, σ x = uJ L U x) : ∀ x ∈ slab 1, x ∉ nullSeg L → σ x = uJ L U x := by
  -- first in the strip number `0`
  have key : ∀ x ∈ slab 1, x ∈ stripN L 0 → σ x = uJ L U x := by
    intro x hx hn
    have hr0 : 0 < x 1 - x 0 := by simpa using hn.1
    have hr1 : x 1 - x 0 < L := by simpa using hn.2
    have hx0 : 0 ≤ x 0 := hx.1
    have hx1 : x 0 ≤ 1 := hx.2
    have hcu : ContinuousWithinAt (uJ L U) (slab 1) x :=
      (contDiffWithinAt_uJ hJ hx hn).continuousWithinAt
    -- the points near `x` on the vertical line
    have hlim : ∀ e : ℝ, (∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • (Pi.single 0 e : Fin (1 + 1) → ℝ) ∈ slab 1) →
        Tendsto (fun s : ℝ => uJ L U (x + s • (Pi.single 0 e : Fin (1 + 1) → ℝ))) (𝓝[>] 0)
          (𝓝 (uJ L U x)) := fun e hev => by
      have h1 : ContinuousAt (fun s : ℝ => x + s • (Pi.single 0 e : Fin (1 + 1) → ℝ)) 0 := by fun_prop
      have h2 : Tendsto (fun s : ℝ => x + s • (Pi.single 0 e : Fin (1 + 1) → ℝ)) (𝓝[>] 0) (𝓝 x) := by
        simpa [ContinuousAt] using h1.tendsto.mono_left nhdsWithin_le_nhds
      exact hcu.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h2, hev⟩)
    rcases hx0.eq_or_lt with h0 | h0
    · have hc2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • (Pi.single 0 1 : Fin (1 + 1) → ℝ) ∈ cutSlab L ∧
          σ x ≤ σ (x + s • (Pi.single 0 1 : Fin (1 + 1) → ℝ)) := by
        filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hr0)] with s hs
        have s1 := hs.2.trans_le (min_le_left _ _)
        have s2 := hs.2.trans_le (min_le_right _ _)
        have hm : x + s • (Pi.single 0 1 : Fin (1 + 1) → ℝ) ∈ cutSlab L := by
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith [hs.1]
        refine ⟨hm, hσ.isotone _ hx _ (cutSlab_sub hm).1 (causalLE_iff.2 ?_)⟩
        constructor <;> simp <;> linarith [hs.1]
      have h1 : σ x ≤ uJ L U x := ge_of_tendsto
        (hlim 1 (hc2.mono fun s hs => (cutSlab_sub hs.1).1)) (hc2.mono fun s hs => by
          rw [← he _ hs.1]; exact hs.2)
      refine le_antisymm h1 ?_
      rw [uJ_bot hJ h0.symm]; exact (hσ.mem_Icc x hx).1
    rcases hx1.eq_or_lt with h1 | h1
    · have hc2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • (Pi.single 0 (-1) : Fin (1 + 1) → ℝ) ∈ cutSlab L ∧
          σ (x + s • (Pi.single 0 (-1) : Fin (1 + 1) → ℝ)) ≤ σ x := by
        filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (sub_pos.2 hr1))] with s hs
        have s1 := hs.2.trans_le (min_le_left _ _)
        have s2 := hs.2.trans_le (min_le_right _ _)
        have hm : x + s • (Pi.single 0 (-1) : Fin (1 + 1) → ℝ) ∈ cutSlab L := by
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith [hs.1]
        refine ⟨hm, hσ.isotone _ (cutSlab_sub hm).1 _ hx (causalLE_iff.2 ?_)⟩
        constructor <;> simp <;> linarith [hs.1]
      have h2 : uJ L U x ≤ σ x := le_of_tendsto
        (hlim (-1) (hc2.mono fun s hs => (cutSlab_sub hs.1).1)) (hc2.mono fun s hs => by
          rw [← he _ hs.1]; exact hs.2)
      refine le_antisymm ?_ h2
      rw [uJ_top hJ h1]; exact (hσ.mem_Icc x hx).2
    · exact he x ⟨⟨h0, h1⟩, hr0, hr1⟩
  intro x hx hn
  obtain ⟨n, h1, h2⟩ := exists_open_strip hJ.pos hx hn
  have hx' : x + shiftL L (-n) ∈ slab 1 := add_shiftL_mem hx
  have hn' : x + shiftL L (-n) ∈ stripN L 0 := by
    constructor <;> simp <;> linarith
  have := key _ hx' hn'
  rwa [hσp x hx, uJ_periodic hJ x hx] at this

/-- The flux of the current through the two faces. -/
lemma flux_cell : ∃ π₀ π₁ : Measure ℝ, IsProbabilityMeasure π₀ ∧ IsProbabilityMeasure π₁ ∧
    ∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) → PeriodicL L φ →
      ∫ x in cell L, fderivWithin ℝ φ (slab 1) x (current (rhoJ hJ.toStripData a e) (uJ L U) x) =
        ∫ s, φ ![1, s] ∂π₁ - ∫ s, φ ![0, s] ∂π₀ := by
  have := isProbabilityMeasure_labels hJ hw
  have hac : labels L a ≪ volume.restrict (Ioo 0 L) := withDensity_absolutelyContinuous _ _
  have c1 : ContinuousOn (fun y => 1 + flow hJ.toFlowData 1 y) (Ioo 0 L) := fun y hy =>
    ((hasDerivAt_flow hJ.toFlowData (by simp) hy).continuousAt.const_add 1).continuousWithinAt
  have m1 : AEMeasurable (fun y => 1 + flow hJ.toFlowData 1 y) (labels L a) :=
    (c1.aemeasurable measurableSet_Ioo).mono_ac hac
  refine ⟨labels L a, (labels L a).map fun y => 1 + flow hJ.toFlowData 1 y, inferInstance,
    inferInstance, fun φ hφ hφp => ?_⟩
  have hφc := hφ.continuousOn
  have hcurp : PeriodicL L (current (rhoJ hJ.toStripData a e) (uJ L U)) := fun x hx n => by
    simp only [current, rhoJ_periodic hJ hw e x hx n, grad_periodicL (uJ_periodic hJ) x hx n]
  rw [integral_cell hJ.pos fun x hx n => by
    have hxs : x ∈ slab 1 := Ioo_subset_Icc_self hx
    rw [fderivWithin_periodicL hφp hxs, hcurp x hxs n], flux_cut hJ hw e hφ]
  have hlab : ∀ f : ℝ → ℝ, ∫ y, f y ∂(labels L a) = ∫ y in Ioo 0 L, a y * f y := fun f => by
    rw [labels, integral_withDensity_eq_integral_toReal_smul₀
      (hw.cont.aemeasurable measurableSet_Ioo).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    rw [ENNReal.toReal_ofReal (hw.pos y hy).le, smul_eq_mul]
  have hsl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, vec (t, r) ∈ slab 1 := fun t ht r => by
    simpa [slab, vec] using ht
  have hcv : ∀ t ∈ Icc (0 : ℝ) 1, Continuous fun r => φ (vec (t, r)) := fun t ht =>
    hφc.comp_continuous (by fun_prop) (hsl t ht)
  have c2 : ContinuousOn (fun y => φ (vec (1, flow hJ.toFlowData 1 y))) (Ioo 0 L) :=
    (hcv 1 (by simp)).comp_continuousOn fun y hy =>
      (hasDerivAt_flow hJ.toFlowData (by simp) hy).continuousAt.continuousWithinAt
  have e1 : ∫ s, φ ![1, s] ∂((labels L a).map fun y => 1 + flow hJ.toFlowData 1 y) =
      ∫ y in Ioo 0 L, a y * φ (vec (1, flow hJ.toFlowData 1 y)) := by
    rw [integral_map m1]
    · exact hlab _
    · have : Continuous fun s : ℝ => φ ![1, s] := by
        have h3 := (hcv 1 (by simp)).comp (continuous_id.sub (continuous_const (y := (1 : ℝ))))
        refine h3.congr fun s => ?_
        simp [vec]
      exact this.aestronglyMeasurable
  have e0 : ∫ s, φ ![0, s] ∂(labels L a) = ∫ y in Ioo 0 L, a y * φ (vec (0, y)) := by
    rw [hlab]; simp [vec]
  have hai := integrable_weight hJ hw
  have key : ∀ f : ℝ → ℝ, ContinuousOn f (Ioo 0 L) → (∃ M, ∀ y ∈ Ioo 0 L, ‖f y‖ ≤ M) →
      IntegrableOn (fun y => a y * f y) (Ioo 0 L) := by
    rintro f hf ⟨M, hM⟩
    refine (hai.mul_const M).mono' ((hw.cont.mul hf).aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy => ?_))
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hw.pos y hy)]
    exact mul_le_mul_of_nonneg_left (hM y hy) (hw.pos y hy).le
  have i1 := key _ c2 (by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
      (hcv 1 (by simp)).continuousOn
    exact ⟨M, fun y hy => hM _ (Ioo_subset_Icc_self (flow_mem hJ.toFlowData (by simp) hy))⟩)
  have i0 := key (fun y => φ (vec (0, y))) (hcv 0 (by simp)).continuousOn (by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
      (hcv 0 (by simp)).continuousOn
    exact ⟨M, fun y hy => hM _ (Ioo_subset_Icc_self hy)⟩)
  rw [e1, e0, ← integral_sub i1 i0]
  refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
  ring

/-- **The conclusions common to Theorem 10.6 and Theorem 10.7**, for any profile satisfying
`JumpData` and any weight of the trajectories satisfying `IsWeight`; the value `e` of the density on the
null segment is arbitrary. -/
theorem core :
    -- 1. the density
    (PeriodicL L (rhoJ hJ.toStripData a e) ∧ (∀ x ∈ nullSeg L, rhoJ hJ.toStripData a e x = e) ∧
      (∀ x ∈ slab 1, x ∉ nullSeg L → 0 < rhoJ hJ.toStripData a e x) ∧
      ∫ x in cell L, rhoJ hJ.toStripData a e x = 1) ∧
    -- 2. the function `u`
    (IsIsotone (d := 1) (uJ L U) ∧ PeriodicL L (uJ L U) ∧
      (∀ x : Fin (1 + 1) → ℝ, x 0 = 0 → uJ L U x = 0) ∧
      (∀ x : Fin (1 + 1) → ℝ, x 0 = 1 → uJ L U x = 1) ∧
      ContDiffOn ℝ ∞ (uJ L U) (slab 1 \ nullSeg L) ∧
      ∀ x ∈ slab 1, x ∉ nullSeg L → Timelike (grad (uJ L U) x)) ∧
    -- 3. `u` is the unique maximizer
    ((∃ E : ℝ, entropy (massL L (rhoJ hJ.toStripData a e)) (grad (uJ L U)) = (E : EReal)) ∧
      ∀ σ, IsIsotone (d := 1) σ → PeriodicL L σ →
        entropy (massL L (rhoJ hJ.toStripData a e)) (grad σ) ≤
          entropy (massL L (rhoJ hJ.toStripData a e)) (grad (uJ L U)) ∧
        (entropy (massL L (rhoJ hJ.toStripData a e)) (grad σ) =
            entropy (massL L (rhoJ hJ.toStripData a e)) (grad (uJ L U)) ↔
          ∀ x ∈ slab 1, x ∉ nullSeg L → σ x = uJ L U x)) ∧
    -- 4. the jump
    (∀ x ∈ nullSeg L, x 0 ∈ Ioo (0 : ℝ) 1 →
      Tendsto (uJ L U) (𝓝[{y | x 1 - x 0 < y 1 - y 0}] x) (𝓝 c) ∧
      Tendsto (uJ L U) (𝓝[{y | y 1 - y 0 < x 1 - x 0}] x) (𝓝 (1 - c))) ∧
    -- 5. the current is the flux of a probability from the bottom face to the top face
    (∃ π₀ π₁ : Measure ℝ, IsProbabilityMeasure π₀ ∧ IsProbabilityMeasure π₁ ∧
      ∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) → PeriodicL L φ →
        ∫ x in cell L, fderivWithin ℝ φ (slab 1) x
            (current (rhoJ hJ.toStripData a e) (uJ L U) x) =
          ∫ s, φ ![1, s] ∂π₁ - ∫ s, φ ![0, s] ∂π₀) ∧
    -- 6. the weak equation
    (∀ φ : (Fin (1 + 1) → ℝ) → ℝ, ContDiffOn ℝ 1 φ (slab 1) → PeriodicL L φ →
      (∀ x : Fin (1 + 1) → ℝ, x 0 = 0 ∨ x 0 = 1 → φ x = 0) →
      ∫ x in cell L, fderivWithin ℝ φ (slab 1) x
        (current (rhoJ hJ.toStripData a e) (uJ L U) x) = 0) := by
  have hL0 : 0 < L := hJ.pos
  have hρm : ∀ S, MeasurableSet S → S ⊆ slab 1 →
      AEMeasurable (rhoJ hJ.toStripData a e) (volume.restrict S) :=
    fun S hS hs => aemeasurable_rhoJ hJ hw e hS hs
  have hρp := rhoJ_periodic hJ hw e
  have hup := uJ_periodic hJ
  obtain ⟨hE, hmax⟩ := maximal_cut hJ hw e
  obtain ⟨π₀, π₁, i₀, i₁, hflux⟩ := flux_cell hJ hw e
  refine ⟨⟨hρp, fun x hx => rhoJ_null hJ hw e hx, fun x hx hn => rhoJ_pos hJ hw e hx hn,
    integral_rhoJ hJ hw e⟩, ⟨isIsotone_uJ hJ, hup, fun x hx => uJ_bot hJ hx,
    fun x hx => uJ_top hJ hx, fun x hx => ?_, fun x hx hn => timelike_grad_uJ hJ hx hn⟩,
    ⟨?_, fun σ hσ hσp => ?_⟩, fun x hx h0 => ?_, ⟨π₀, π₁, i₀, i₁, hflux⟩, fun φ hφ hφp hφ0 => ?_⟩
  · obtain ⟨n, h1⟩ := exists_open_strip hL0 hx.1 hx.2
    exact (contDiffWithinAt_uJ hJ hx.1 h1).mono sdiff_subset
  · rw [entropy_massL hL0 hρm hρp (grad_periodicL hup)]; exact hE
  · rw [entropy_massL hL0 hρm hρp (grad_periodicL hup), entropy_massL hL0 hρm hρp (grad_periodicL hσp)]
    obtain ⟨h1, h2⟩ := hmax σ hσ
    refine ⟨h1, h2.trans ⟨eq_off_null hJ hw hσ hσp, fun he x hx => ?_⟩⟩
    refine he x (cutSlab_sub hx).1 ?_
    rintro ⟨-, n, hn⟩
    have h3 : (0 : ℝ) < n := pos_of_mul_pos_left (hn ▸ hx.2.1) hL0.le
    have h4 : (n : ℝ) < 1 := by
      have := hx.2.2; rw [hn] at this; exact lt_of_mul_lt_mul_right (by linarith) hL0.le
    have h5 : 0 < n := by exact_mod_cast h3
    have h6 : n < 1 := by exact_mod_cast h4
    omega
  · obtain ⟨-, n, hn⟩ := hx
    exact ⟨tendsto_uJ_past hJ h0 hn, tendsto_uJ_future hJ h0 hn⟩
  · rw [hflux φ hφ hφp]
    simp [hφ0]

end

end EntropicTime.Jump
