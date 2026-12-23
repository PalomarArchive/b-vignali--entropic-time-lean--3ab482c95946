module

public import Mathlib
public import EntropicTime.Cylinder

/-!
# The glued time is the only maximizer

For the density `ρ = 4 w` of a family of patches (`Cylinder.lean`), the function `u = s` maximizes the
entropy among **all** functions which are isotone for the causal order with values in `[0, 1]`, and
every maximizer is equal to `u` on the closed fundamental domain.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace EntropicTime.Laminate

/-- A monotone function on `(0, 1)` with values in `[0, 1]` and derivative `1` almost everywhere is the
identity. -/
lemma eq_id_of_deriv {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo 0 1))
    (h01 : ∀ s ∈ Ioo (0 : ℝ) 1, f s ∈ Icc (0 : ℝ) 1)
    (hd : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), HasDerivAt f 1 s) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    f s = s := by
  have key : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1, a < b → b - a ≤ f b - f a := by
    intro a ha b hb hab
    have hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha.1.le hb.2.le
    set S := Ioo a b ∩ {s | HasDerivAt f 1 s} with hS
    have hSm : MeasurableSet S := by
      have : {s | HasDerivAt f 1 s} = {s | DifferentiableAt ℝ f s} ∩ (deriv f) ⁻¹' {1} := by
        ext s
        exact ⟨fun h => ⟨h.differentiableAt, h.deriv⟩, fun h => by
          have := h.1.hasDerivAt; rwa [show deriv f s = 1 from h.2] at this⟩
      rw [hS, this]
      exact measurableSet_Ioo.inter ((measurableSet_of_differentiableAt ℝ f).inter
        ((measurable_deriv f) (measurableSet_singleton 1)))
    have h1 : volume S = ENNReal.ofReal (b - a) := by
      rw [← Real.volume_Ioo]
      refine measure_congr ?_
      have h2 := (ae_restrict_iff' measurableSet_Ioo).1 hd
      filter_upwards [h2] with s hs
      exact ⟨fun h => h.1, fun h => ⟨h, hs (hsub h)⟩⟩
    have h2 := lintegral_deriv_eq_volume_image_of_monotoneOn (f := f) (f' := fun _ => 1) hSm
      (fun s hs => hs.2.hasDerivWithinAt) (hf.mono (inter_subset_left.trans hsub))
    rw [ENNReal.ofReal_one, lintegral_const, one_mul, Measure.restrict_apply_univ, h1] at h2
    have h3 : volume (f '' S) ≤ volume (Icc (f a) (f b)) := measure_mono (by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨hf ha (hsub hs.1) hs.1.1.le, hf (hsub hs.1) hb hs.1.2.le⟩)
    rw [← h2, Real.volume_Icc] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (hf ha hb hab.le))).1 h3
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hm : max s (1 - ε) < 1 := max_lt hs.2 (by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_between hm
    have hsb := (le_max_left _ _).trans_lt hb1
    have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans hsb, hb2⟩
    linarith [key s hs b hb hsb, (h01 b hb).2, (le_max_right s (1 - ε)).trans_lt hb1]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨a, ha1, ha2⟩ := exists_between (lt_min hs.1 hε)
    have has := ha2.trans_le (min_le_left _ _)
    have ha : a ∈ Ioo (0 : ℝ) 1 := ⟨ha1, has.trans hs.2⟩
    linarith [key a ha s hs has, (h01 a ha).1, ha2.trans_le (min_le_right _ _)]

namespace Patches

variable {I : Set ℝ} {c : ℕ → Plane} {r : ℕ → ℝ} {z₀ : Plane} {C : ℕ → Set Mat}
  {h : ℕ → Plane → Plane} (H : Patches I c r z₀ C h)

include H

/-- The same foliation, for the measurable version of the differential. -/
lemma isFoliated' : IsFoliated (d := 1) (mass (density I h))
    ((openSlab 1).indicator (grad (timeFn h))) (volume.restrict (Ioo (0 : ℝ) 1)) H.curve := by
  refine ⟨H.isFoliated.measurable, H.isFoliated.map_eq, H.isFoliated.interior,
    H.isFoliated.causal, ?_⟩
  filter_upwards [H.isFoliated.deriv, H.isFoliated.interior] with y h1 h2
  filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with s hs hs01
  rwa [indicator_of_mem (show H.curve (y, s) ∈ openSlab 1 from h2 s hs01)]

lemma ae_mass_good : ∀ᵐ x ∂(mass (density I h)), coord x ∈ Sq ∧ coord x ∈ good I h := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  exact ae_box (H.ae_good.mono fun z hz hzS => ⟨by simpa using hzS, by simpa using hz⟩)

lemma timelike_ae : ∀ᵐ x ∂(mass (density I h)), Timelike (grad (d := 1) (timeFn h) x) := by
  filter_upwards [H.ae_mass_good] with x hx
  rw [H.grad_timeFn hx.1.1 hx.1.2 hx.2]
  exact timelike_covec hx.2.2

lemma indicator_ae : (openSlab 1).indicator (grad (timeFn h)) =ᵐ[mass (density I h)]
    grad (d := 1) (timeFn h) := by
  filter_upwards [H.ae_mass_good] with x hx
  exact indicator_of_mem (show x ∈ openSlab 1 from hx.1.1) _

/-- If an isotone function has the same differential, it is the parameter of almost every trajectory. -/
lemma along_curve {σ : (Fin (1 + 1) → ℝ) → ℝ} (hσ : IsIsotone (d := 1) σ)
    (hg : grad σ =ᵐ[mass (density I h)] grad (d := 1) (timeFn h)) :
    ∀ᵐ y ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ s ∈ Ioo (0 : ℝ) 1, σ (H.curve (y, s)) = s := by
  have h1 : ∀ᵐ w ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))),
      grad σ (H.curve w) = grad (d := 1) (timeFn h) (H.curve w) ∧
        Timelike (grad (d := 1) (timeFn h) (H.curve w)) := by
    have h2 := hg.and H.timelike_ae
    rw [← H.isFoliated.map_eq] at h2
    exact ae_of_ae_map H.isFoliated.measurable.aemeasurable h2
  filter_upwards [Measure.ae_ae_of_ae_prod h1, H.isFoliated.interior, H.isFoliated.causal,
    H.isFoliated.deriv] with y h1 hi hc hd s hs
  have hin : ∀ s ∈ Ioo (0 : ℝ) 1, H.curve (y, s) ∈ slab 1 := fun s hs =>
    ⟨(hi s hs).1.le, (hi s hs).2.le⟩
  refine eq_id_of_deriv (f := fun s => σ (H.curve (y, s)))
    (fun s hs s' hs' hss => hσ.isotone _ (hin s hs) _ (hin s' hs') (hc s hs s' hs' hss))
    (fun s hs => hσ.mem_Icc _ (hin s hs)) ?_ hs
  filter_upwards [h1, hd, ae_restrict_mem measurableSet_Ioo] with s hs hs' hs01
  by_cases hdiff : DifferentiableWithinAt ℝ σ (slab 1) (H.curve (y, s))
  · have h2 := (hdiff.hasFDerivWithinAt.hasFDerivAt (slab_mem_nhds (hi s hs01))).comp_hasDerivAt s hs'
    rw [fderivWithin_eq_pair, split_unsplit, hs.1, pair_A_self hs.2] at h2
    exact h2
  · have : grad σ (H.curve (y, s)) = 0 := by
      ext <;> simp [grad, fderivWithin_zero_of_not_differentiableWithinAt hdiff]
    have h3 := hs.2.fst_pos
    rw [← hs.1, this] at h3
    exact absurd h3 (by simp)

/-- The points where an isotone function with the same differential is equal to `u` are dense. -/
lemma dense_eq {σ : (Fin (1 + 1) → ℝ) → ℝ} (hσ : IsIsotone (d := 1) σ)
    (hg : grad σ =ᵐ[mass (density I h)] grad (d := 1) (timeFn h)) {U : Set Plane} (hU : IsOpen U)
    (hUS : U ⊆ Sq) (hne : U.Nonempty) : ∃ p ∈ U, σ (vec p) = timeFn h (vec p) := by
  obtain ⟨p, hp⟩ := hne
  have hk : Continuous fun w : ℝ × ℝ => H.homeoT.symm (w.2, w.1) :=
    H.homeoT.symm.continuous.comp (by fun_prop)
  have hVo := hU.preimage hk
  have hpV : ((H.homeoT p).2, (H.homeoT p).1) ∈
      (fun w : ℝ × ℝ => H.homeoT.symm (w.2, w.1)) ⁻¹' U := by
    have := H.homeoT.symm_apply_apply p
    rw [mem_preimage, Prod.mk.eta, this]; exact hp
  obtain ⟨A, B, hA, hB, hpA, hpB, hAB⟩ := isOpen_prod_iff.1 hVo _ _ hpV
  have hpS := H.homeoT_mem.2 (hUS hp)
  have h1 := (ae_restrict_iff' measurableSet_Ioo).1 (H.along_curve hσ hg)
  have h2 : (A ∩ Ioo (0 : ℝ) 1).Nonempty := ⟨_, hpA, hpS.2⟩
  obtain ⟨y, hy, hyA⟩ := (Measure.dense_of_ae h1).inter_open_nonempty _ (hA.inter isOpen_Ioo) h2
  obtain ⟨s, hs'⟩ : ∃ s, s = (H.homeoT p).1 := ⟨_, rfl⟩
  rw [← hs'] at hpB
  have hs : s ∈ Ioo (0 : ℝ) 1 := hs' ▸ hpS.1
  have hyU : ((y, s) : ℝ × ℝ) ∈ (fun w : ℝ × ℝ => H.homeoT.symm (w.2, w.1)) ⁻¹' U :=
    hAB ⟨hy.1, hpB⟩
  refine ⟨H.homeoT.symm (s, y), hyU, ?_⟩
  exact (hyA hy.2 s hs).trans (H.timeFn_curve hy.2 hs).symm

/-- An isotone function with the same differential is equal to `u` on the fundamental domain. -/
lemma eqOn_box {σ : (Fin (1 + 1) → ℝ) → ℝ} (hσ : IsIsotone (d := 1) σ)
    (hg : grad σ =ᵐ[mass (density I h)] grad (d := 1) (timeFn h)) :
    EqOn σ (timeFn h) (box 1) := by
  intro x hx
  have hx0 : x 0 ∈ Icc (0 : ℝ) 1 := ⟨hx.1 0, hx.2 0⟩
  have hx1 : x 1 ∈ Icc (0 : ℝ) 1 := ⟨hx.1 1, hx.2 1⟩
  have hu := H.isIsotone_timeFn
  -- approach by points of the square in the future (`e = 1`) or in the past (`e = -1`)
  have app : ∀ e : ℝ, |e| = 1 → (∀ᶠ δ in 𝓝[>] (0 : ℝ), x 0 + e * δ ∈ Ioo (0 : ℝ) 1) → ∀ ε > 0,
      ∃ p ∈ Sq, σ (vec p) = timeFn h (vec p) ∧ |p.2 - x 1| < e * (p.1 - x 0) ∧
        |timeFn h (vec p) - timeFn h x| < ε := by
    intro e he hev ε hε
    have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
    set U : Set Plane := {p | p ∈ Sq ∧ |p.2 - x 1| < e * (p.1 - x 0) ∧
        |timeFn h (vec p) - timeFn h x| < ε} with hU
    have hUo : IsOpen U := by
      have hUe : U = Sq ∩ ({p | |p.2 - x 1| < e * (p.1 - x 0)} ∩
          {p | |timeFn h (vec p) - timeFn h x| < ε}) := rfl
      rw [hUe]
      refine IsOpen.inter (isOpen_Ioo.prod isOpen_Ioo) (IsOpen.inter ?_ ?_)
      · exact isOpen_lt (f := fun p : Plane => |p.2 - x 1|) (g := fun p => e * (p.1 - x 0))
          (by fun_prop) (by fun_prop)
      · have := H.continuous_timeFn
        exact isOpen_lt (f := fun p : Plane => |timeFn h (vec p) - timeFn h x|) (g := fun _ => ε)
          (by fun_prop) (by fun_prop)
    have hne : U.Nonempty := by
      have hc : Tendsto (fun δ : ℝ => timeFn h (vec (x 0 + e * δ, x 1 + δ * (1 / 2 - x 1))))
          (𝓝[>] 0) (𝓝 (timeFn h x)) := by
        have h1 : Continuous fun δ : ℝ => timeFn h (vec (x 0 + e * δ, x 1 + δ * (1 / 2 - x 1))) :=
          H.continuous_timeFn.comp (by fun_prop)
        have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        have h3 : vec (x 0 + e * 0, x 1 + 0 * (1 / 2 - x 1)) = x := by
          rw [mul_zero, zero_mul, add_zero, add_zero]; exact vec_coord x
        rwa [h3] at h2
      have h4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), timeFn h (vec (x 0 + e * δ, x 1 + δ * (1 / 2 - x 1))) ∈
          Metric.ball (timeFn h x) ε := hc (Metric.ball_mem_nhds _ hε)
      have h5 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
      obtain ⟨δ, ⟨h4, h5⟩, h6, h7⟩ := ((h4.and h5).and (hev.and self_mem_nhdsWithin)).exists
      have hδ : (0 : ℝ) < δ := h7
      refine ⟨(x 0 + e * δ, x 1 + δ * (1 / 2 - x 1)), ⟨h6, ?_, ?_⟩, ?_, ?_⟩
      · show 0 < x 1 + δ * (1 / 2 - x 1)
        nlinarith [mul_nonneg (sub_nonneg.2 h5.le) hx1.1]
      · show x 1 + δ * (1 / 2 - x 1) < 1
        nlinarith [mul_nonneg (sub_nonneg.2 h5.le) (sub_nonneg.2 hx1.2)]
      · show |x 1 + δ * (1 / 2 - x 1) - x 1| < e * (x 0 + e * δ - x 0)
        rw [add_sub_cancel_left, add_sub_cancel_left, ← mul_assoc, hee, one_mul, abs_mul,
          abs_of_pos hδ]
        have : |1 / 2 - x 1| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hx1.2], by linarith [hx1.1]⟩
        nlinarith
      · simpa [Real.dist_eq] using h4
    obtain ⟨p, hp, hpe⟩ := H.dense_eq hσ hg hUo (fun p hp => hp.1) hne
    exact ⟨p, hp.1, hpe, hp.2⟩
  have hxs : x ∈ slab 1 := hx0
  refine le_antisymm ?_ ?_
  · rcases hx0.2.eq_or_lt with h1 | h1
    · rw [H.timeFn_face (Or.inr h1), h1]; exact (hσ.mem_Icc x hxs).2
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨p, hp, h2, h3, h4⟩ := app 1 (by simp) (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (sub_pos.2 h1))] with δ h5 h6
        have h5 : (0 : ℝ) < δ := h5
        have h6 : δ < 1 - x 0 := h6
        exact ⟨by linarith [hx0.1], by linarith⟩) ε hε
      have h5 : σ x ≤ σ (vec p) := hσ.isotone _ hxs _ ⟨hp.1.1.le, hp.1.2.le⟩
        (causalLE_iff.2 (by simpa using h3.le))
      linarith [(abs_lt.1 h4).2]
  · rcases hx0.1.eq_or_lt with h1 | h1
    · rw [H.timeFn_face (Or.inl h1.symm), ← h1]; exact (hσ.mem_Icc x hxs).1
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨p, hp, h2, h3, h4⟩ := app (-1) (by simp) (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds h1)] with δ h5 h6
        have h5 : (0 : ℝ) < δ := h5
        have h6 : δ < x 0 := h6
        exact ⟨by linarith, by linarith [hx0.2]⟩) ε hε
      have h5 : σ (vec p) ≤ σ x := hσ.isotone _ ⟨hp.1.1.le, hp.1.2.le⟩ _ hxs
        (causalLE_iff.2 (by
          rw [abs_sub_comm]; refine h3.le.trans (le_of_eq ?_); simp))
      linarith [(abs_lt.1 h4).1]

/-- **The glued time is the only maximizer.** If `ρ ln ρ` is integrable, then for every isotone `σ`
with values in `[0, 1]`, `∫ F(dσ) dμ ≤ ∫ F(du) dμ`, with equality if and only if `σ = u` on the closed
fundamental domain. -/
theorem maximal (hI : MeasurableSet I)
    (hlog : IntegrableOn (fun x => density I h x * Real.log (density I h x)) (box 1))
    {σ : (Fin (1 + 1) → ℝ) → ℝ} (hσ : IsIsotone (d := 1) σ) :
    entropy (mass (density I h)) (grad σ) ≤ entropy (mass (density I h)) (grad (timeFn h)) ∧
      (entropy (mass (density I h)) (grad σ) = entropy (mass (density I h)) (grad (timeFn h)) ↔
        EqOn σ (timeFn h) (box 1)) := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have h1 := H.isFoliated'.calibration (measurable_grad_indicator (timeFn h)) (by
      filter_upwards [H.timelike_ae, H.indicator_ae] with x hx hx'
      rwa [hx']) ((H.integrable_log hI hlog).congr (by
      filter_upwards [H.indicator_ae] with x hx
      rw [hx])) hσ
  rw [entropy_congr H.indicator_ae] at h1
  refine ⟨h1.1, h1.2.trans ⟨fun h2 => H.eqOn_box hσ (h2.trans H.indicator_ae), fun h2 => ?_⟩⟩
  refine EventuallyEq.trans ?_ H.indicator_ae.symm
  filter_upwards [H.ae_mass_good] with x hx
  have h3 : σ =ᶠ[𝓝 x] timeFn h := by
    have : IsOpen (coord ⁻¹' Sq) := (isOpen_Ioo.prod isOpen_Ioo).preimage continuous_coord
    filter_upwards [this.mem_nhds hx.1] with y hy
    refine h2 ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
    · exact hy.1.1.le
    · exact hy.2.1.le
    · exact hy.1.2.le
    · exact hy.2.2.le
  simp only [grad]
  rw [(h3.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h3.eq_of_nhds]

lemma isProbabilityMeasure : IsProbabilityMeasure (mass (density I h)) := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact H.isFoliated.isProbabilityMeasure

/-- The gradient is integrable, with an explicit bound: `u` is in `W^{1,1}`. -/
lemma lintegral_grad_le : ∫⁻ x in box 1, ENNReal.ofReal ‖grad (d := 1) (timeFn h) x‖ ≤ 1 := by
  have hm : Measurable fun p => fderiv ℝ (pair₀ h) (nul p) :=
    (measurable_fderiv ℝ (pair₀ h)).comp nul.continuous.measurable
  have hae : ∀ᵐ x ∂(volume.restrict (box 1)), coord x ∈ Sq ∧ coord x ∈ good I h :=
    ae_box (H.ae_good.mono fun z hz hzS => ⟨by simpa using hzS, by simpa using hz⟩)
  refine le_trans (le_of_eq ?_) H.lintegral_time_deriv_le
  have h1 := measurePreserving_coord.setLIntegral_comp_preimage_emb
      ((MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding)
      (fun p => ENNReal.ofReal (su (fderiv ℝ (pair₀ h) (nul p)) + sv (fderiv ℝ (pair₀ h) (nul p)))) Sq
  rw [← h1, Measure.restrict_congr_set box_ae]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [H.grad_timeFn hx.1.1 hx.1.2 hx.2]
  have h2 : Timelike (covec (fderiv ℝ (pair₀ h) (nul (coord x)))) := timelike_covec hx.2.2
  rw [Prod.norm_def, max_eq_left, Real.norm_of_nonneg h2.fst_pos.le]
  · rfl
  · rw [Real.norm_of_nonneg h2.fst_pos.le]; exact h2.le

end Patches

end EntropicTime.Laminate
