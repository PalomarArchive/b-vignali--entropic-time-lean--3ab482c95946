module

public import Mathlib
public import EntropicTime.Sobolev3

/-!
# Absolute continuity on the fibers, time reversal, and the two-sided estimates
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace EntropicTime.Sobolev

variable {d : ℕ}

/-! ### Change of the density on a null set -/

lemma mass_congr {ρ ρ' : (Fin (d + 1) → ℝ) → ℝ} (h : ρ =ᵐ[volume.restrict (box d)] ρ') :
    mass ρ = mass ρ' :=
  withDensity_congr_ae (h.mono fun x hx => by simp only [hx])

lemma HasBounds.congr {ρ ρ' : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
    (h : ρ =ᵐ[volume.restrict (box d)] ρ') : HasBounds ρ' m M :=
  ⟨hb.pos, hb.aemeasurable.congr h, by filter_upwards [hb.bounds, h] with x h1 h2; rwa [← h2],
    by rw [← hb.integral_eq_one]; exact integral_congr_ae h.symm⟩

lemma IsCritical.congr {ρ ρ' u : (Fin (d + 1) → ℝ) → ℝ} (hc : IsCritical ρ u)
    (h : ρ =ᵐ[volume.restrict (box d)] ρ') : IsCritical ρ' u :=
  ⟨hc.isotone, hc.periodic, hc.timelike, by rw [← mass_congr h]; exact hc.firstVar_le⟩

/-! ### Absolute continuity on the fibers, one-sided form -/

lemma fiber_ac {f : ℝ → ℝ} (hf : RisingSun.IsFiber 0 1 f)
    (h0 : (RisingSun.eta hf id).singularPart volume univ = 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 - f t) = ∫⁻ τ in Ioc t 1, ENNReal.ofReal (deriv f τ) := by
  set ν := RisingSun.nu hf
  have hfin : IsFiniteMeasure (RisingSun.eta hf id) :=
    ⟨lt_top_iff_ne_top.2 (RisingSun.eta_ne_top hf isWeight_id _)⟩
  have h1 : RisingSun.eta hf id ≪ volume :=
    (Measure.singularPart_eq_zero _ _).1 (Measure.measure_univ_eq_zero.1 h0)
  have h2 : ν (Ioc t 1) = ENNReal.ofReal (1 - f t) := by
    rw [RisingSun.nu_Ioc hf ht.1 ht.2.le, hf.eq_one 1 le_rfl]
  have h3 : ν.restrict (Ioc t 1) ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
    rw [Measure.restrict_apply hA]
    have h4 : RisingSun.eta hf id A = 0 := h1 hA0
    rw [RisingSun.eta, withDensity_apply_eq_zero (by fun_prop)] at h4
    refine measure_mono_null (fun x hx => ?_) h4
    have : 0 < x := ht.1.trans hx.2.1
    exact ⟨by simpa using this, hx.1⟩
  have h5 := Measure.withDensity_rnDeriv_eq _ _ h3
  have h6 := Measure.rnDeriv_restrict (μ := ν) (ν := volume) (s := Ioc t 1) measurableSet_Ioc
  rw [← h2, ← Measure.restrict_apply_self ν, ← h5, withDensity_apply _ measurableSet_Ioc]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h6, ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (RisingSun.g_ae_eq hf fun _ => 1),
    ae_restrict_of_ae (Measure.rnDeriv_lt_top ν volume)] with x h7 h8 h9 h10
  rw [h7, indicator_of_mem h8]
  simp only [RisingSun.g, one_mul] at h9
  rw [← h9, ENNReal.ofReal_toReal h10.ne]

/-- For almost every `y` in the unit cell, `t ↦ u (t, y)` is the integral of its derivative from the
upper face, and tends to `1` there. -/
theorem one_sided {ρ u : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
    (hcr : IsCritical ρ u) : ∀ᵐ y ∂(volume.restrict (Icc (0 : Fin d → ℝ) 1)),
      IntegrableOn (fun τ => (grad u (pt τ y)).1) (Icc 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, 1 - u (pt t y) = ∫ τ in t..1, (grad u (pt τ y)).1 := by
  obtain ⟨ρ', hρ', hae⟩ := hb.aemeasurable
  have hb' := hb.congr hae
  have hs := isReg_reg hcr.isotone hcr.periodic
  set s := reg u
  have hcr' : IsCritical ρ' s := (hcr.congr hae).reg
  filter_upwards [singularPart_zero hs hρ' hb' hcr', ae_restrict_of_ae (ae_fiber_deriv hs),
    ae_restrict_of_ae (fiber_mass_le hs), ae_restrict_of_ae (ae_fiber_of_ae (ae_reg hcr.isotone))]
    with y h1 h2 h3 h4
  have h0 : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 := by
    rw [← restrict_Ioo_eq_restrict_Icc]; exact ae_restrict_mem measurableSet_Ioo
  have h5 : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      0 ≤ (grad u (pt t y)).1 ∧ fderiv ℝ s (pt t y) (e₀ d) = (grad u (pt t y)).1 ∧
      deriv (fun t => s (pt t y)) t = (grad u (pt t y)).1 := by
    filter_upwards [h0, ae_restrict_of_ae h4, ae_restrict_of_ae h2] with t ht h6 h7
    have ht' : pt t y ∈ openSlab d := ht
    have h8 := (h6 ht').2.2.2
    have h9 : fderiv ℝ s (pt t y) (e₀ d) = (grad u (pt t y)).1 := by
      rw [← h8, grad_eq _ ht']
    exact ⟨(hcr.isotone.causal_grad ht').fst_nonneg, h9, by rw [h7.deriv, h9]⟩
  have hint : IntegrableOn (fun τ => (grad u (pt τ y)).1) (Icc 0 1) := by
    refine ⟨?_, ?_⟩
    · refine AEStronglyMeasurable.congr
        (f := fun t => fderiv ℝ s (pt t y) (e₀ d)) ?_ (h5.mono fun t ht => ht.2.1)
      exact ((measurable_fderiv_apply_const ℝ s _).comp (continuous_pt y).measurable
        ).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_ofReal (h5.mono fun t ht => ht.1)]
      refine lt_of_le_of_lt (le_trans (le_of_eq (lintegral_congr_ae ?_)) h3) ENNReal.one_lt_top
      filter_upwards [h5] with t ht
      rw [ht.2.1]
  refine ⟨hint, ?_⟩
  have hs1 : ∀ t, s (pt t y) ≤ 1 := fun t => (hs.global.mem_Icc _).2
  have h6 : ∀ t ∈ Ioo (0 : ℝ) 1, 1 - s (pt t y) = ∫ τ in t..1, (grad u (pt τ y)).1 := by
    intro t ht
    have h7 := fiber_ac (hs.fiber y) h1 ht
    have hsub : Ioc t 1 ⊆ Icc 0 1 := fun a ha => ⟨ht.1.le.trans ha.1.le, ha.2⟩
    have h8 := ae_restrict_of_ae_restrict_of_subset hsub h5
    rw [lintegral_congr_ae (h8.mono fun t ht => by simp only [ht.2.2] :
      (fun τ => ENNReal.ofReal (deriv (fun t => s (pt t y)) τ)) =ᵐ[volume.restrict (Ioc t 1)]
        fun τ => ENNReal.ofReal (grad u (pt τ y)).1), ← ofReal_integral_eq_lintegral_ofReal
        (hint.mono_set hsub) (h8.mono fun t ht => ht.1),
      ENNReal.ofReal_eq_ofReal_iff (by linarith [hs1 t])
        (integral_nonneg_of_ae (h8.mono fun t ht => ht.1))] at h7
    rw [intervalIntegral.integral_of_le ht.2.le]; exact h7
  have hcont : ContinuousOn (fun t => s (pt t y)) (Ioo 0 1) := by
    have h7 := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
      (f := fun τ => (grad u (pt τ y)).1) (a := 0) (b := 1) (by rwa [uIcc_of_le zero_le_one])
    rw [uIcc_of_le zero_le_one] at h7
    refine ((continuousOn_const (c := (1 : ℝ))).sub (h7.mono Ioo_subset_Icc_self)).congr
      fun t ht => ?_
    have := h6 t ht
    simp only [Pi.sub_apply]
    linarith
  intro t ht
  rw [← h6 t ht]
  congr 1
  have hg := isGlobal_ext_of_isotone hcr.isotone
  have hsu : ∀ t ∈ Ioo (0 : ℝ) 1, s (pt t y) = rc (ext u) (pt t y) := fun t ht =>
    ext_of_mem _ (show pt t y ∈ openSlab d from ht)
  have huu : ext u (pt t y) = u (pt t y) := ext_of_mem u (show pt t y ∈ openSlab d from ht)
  refine le_antisymm ?_ ?_
  · rw [hsu t ht, ← huu]; exact le_rc hg _
  · have h7 : Tendsto (fun a => s (pt a y)) (𝓝[<] t) (𝓝 (s (pt t y))) :=
      ((hcont t ht).continuousAt (isOpen_Ioo.mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h7 ?_
    filter_upwards [Ioo_mem_nhdsLT ht.1] with a ha
    have h8 := rc_le hg (x := pt a y) (sub_pos.2 ha.2)
    rw [pt_add, add_sub_cancel, huu] at h8
    rw [hsu a ⟨ha.1, ha.2.trans ht.2⟩]; exact h8

/-! ### Time reversal -/

/-- The reflection `(t, x) ↦ (1 - t, x)`. -/
def refl (x : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ := Fin.cons (1 - x 0) fun i => x i.succ

/-- The time-reversed function `1 - u (1 - t, x)`. -/
def rev (u : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) : ℝ := 1 - u (refl x)

@[simp] lemma refl_zero (x : Fin (d + 1) → ℝ) : refl x 0 = 1 - x 0 := rfl
@[simp] lemma refl_succ (x : Fin (d + 1) → ℝ) (i : Fin d) : refl x i.succ = x i.succ := rfl

lemma refl_refl (x : Fin (d + 1) → ℝ) : refl (refl x) = x := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma refl_pt (t : ℝ) (y : Fin d → ℝ) : refl (pt t y) = pt (1 - t) y := rfl

lemma rev_rev (u : (Fin (d + 1) → ℝ) → ℝ) : rev (rev u) = u := by
  ext x; simp [rev, refl_refl]

lemma refl_mem_openSlab {x : Fin (d + 1) → ℝ} (hx : x ∈ openSlab d) : refl x ∈ openSlab d := by
  have h1 := hx.1; have h2 := hx.2
  constructor <;> simp only [refl_zero] <;> linarith

lemma refl_mem_slab {x : Fin (d + 1) → ℝ} (hx : x ∈ slab d) : refl x ∈ slab d := by
  have h1 := hx.1; have h2 := hx.2
  constructor <;> simp only [refl_zero] <;> linarith

lemma causalLE_refl {x y : Fin (d + 1) → ℝ} (h : CausalLE x y) : CausalLE (refl y) (refl x) := by
  have e : (WithLp.toLp 2 fun i : Fin d => (refl x - refl y) i.succ : EuclideanSpace ℝ (Fin d)) =
      -WithLp.toLp 2 fun i : Fin d => (y - x) i.succ := by ext i; simp
  rw [causalLE_iff] at h ⊢
  rw [e, norm_neg]; simp only [refl_zero]; linarith

lemma isIsotone_rev {u : (Fin (d + 1) → ℝ) → ℝ} (hu : IsIsotone u) : IsIsotone (rev u) := by
  refine ⟨fun x hx => ?_, fun x hx y hy h => ?_⟩
  · have := hu.mem_Icc _ (refl_mem_slab hx)
    constructor <;> unfold rev <;> linarith [this.1, this.2]
  · have := hu.isotone _ (refl_mem_slab hy) _ (refl_mem_slab hx) (causalLE_refl h)
    unfold rev; linarith

lemma refl_add_shift (x : Fin (d + 1) → ℝ) (k : Fin d → ℤ) : refl (x + shift k) = refl x + shift k := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma periodic_rev {u : (Fin (d + 1) → ℝ) → ℝ} (hu : Periodic u) : Periodic (rev u) :=
  fun x hx k => by unfold rev; rw [refl_add_shift, hu _ (refl_mem_slab hx)]

lemma measurePreserving_refl : MeasurePreserving (refl (d := d)) volume volume := by
  have h := volume_preserving_pi (α' := fun _ : Fin (d + 1) => ℝ) (β' := fun _ => ℝ)
    (f := fun i => Fin.cases (fun t => 1 - t) (fun _ t => t) i) (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Measure.measurePreserving_sub_left volume 1
      · exact MeasurePreserving.id volume)
  convert h using 1
  ext x i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma refl_preimage_box : refl ⁻¹' box d = box d := by
  ext x
  simp only [box, mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_succ, refl_zero, refl_succ,
    Pi.zero_apply, Pi.one_apply]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨by linarith, h2⟩, by linarith, h4⟩

lemma measurePreserving_refl_box :
    MeasurePreserving (refl (d := d)) (volume.restrict (box d)) (volume.restrict (box d)) := by
  have := measurePreserving_refl.restrict_preimage (measurableSet_box (d := d))
  rwa [refl_preimage_box] at this

/-- The homeomorphism underlying `refl`. -/
lemma measurableEmbedding_refl : MeasurableEmbedding (refl (d := d)) :=
  (MeasurableEquiv.mk ⟨refl, refl, refl_refl, refl_refl⟩ measurePreserving_refl.measurable
    measurePreserving_refl.measurable).measurableEmbedding

lemma lintegral_refl (f : (Fin (d + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ x in box d, f (refl x) = ∫⁻ x in box d, f x :=
  measurePreserving_refl_box.lintegral_comp_emb measurableEmbedding_refl f

/-- The linear part of `refl`. -/
noncomputable def reflL (d : ℕ) : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
  ContinuousLinearMap.id ℝ _ -
    ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0).smulRight (e₀ d)

lemma hasFDerivAt_refl (x : Fin (d + 1) → ℝ) : HasFDerivAt refl (reflL d) x := by
  have e : refl = fun x : Fin (d + 1) → ℝ => reflL d x + e₀ d := by
    ext x i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [reflL]; ring
    · simp [reflL]
  rw [e]
  exact (reflL d).hasFDerivAt.add_const _

lemma grad_rev {u : (Fin (d + 1) → ℝ) → ℝ} {x : Fin (d + 1) → ℝ} (hx : x ∈ openSlab d)
    (hu : DifferentiableAt ℝ u (refl x)) :
    grad (rev u) x = ((grad u (refl x)).1, -(grad u (refl x)).2) := by
  have h1 : HasFDerivAt (rev u) (-((fderiv ℝ u (refl x)).comp (reflL d))) x :=
    (hu.hasFDerivAt.comp x (hasFDerivAt_refl x)).const_sub 1
  rw [grad_eq _ hx, grad_eq _ (refl_mem_openSlab hx), h1.fderiv]
  have e0 : reflL d (e₀ d) = -e₀ d := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i
    · simp [reflL]; norm_num
    · simp [reflL]
  have e1 : ∀ i : Fin d, reflL d (Pi.single i.succ 1) = Pi.single i.succ 1 := fun i => by
    simp [reflL]
  ext i
  · simp [e0]
  · simp [e1]

lemma ae_refl {P : (Fin (d + 1) → ℝ) → Prop} (h : ∀ᵐ x ∂(volume.restrict (box d)), P x) :
    ∀ᵐ x ∂(volume.restrict (box d)), P (refl x) :=
  measurePreserving_refl_box.quasiMeasurePreserving.ae h

lemma ae_diff {u : (Fin (d + 1) → ℝ) → ℝ} (hu : IsIsotone u) :
    ∀ᵐ x ∂(volume.restrict (box d)), x ∈ openSlab d ∧ DifferentiableAt ℝ u x ∧
      DifferentiableAt ℝ u (refl x) := by
  have h := ae_box (ae_differentiableAt_of_isotone hu)
  filter_upwards [h, ae_refl h] with x h1 h2 using ⟨h1.1, h1.2, h2.2⟩

lemma HasBounds.rev {ρ : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M) :
    HasBounds (fun x => ρ (refl x)) m M :=
  ⟨hb.pos, hb.aemeasurable.comp_quasiMeasurePreserving
    measurePreserving_refl_box.quasiMeasurePreserving, ae_refl hb.bounds, by
      rw [← hb.integral_eq_one]
      exact measurePreserving_refl_box.integral_comp measurableEmbedding_refl ρ⟩

/-- Time reversal preserves the hypotheses. -/
lemma IsCritical.rev {ρ u : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
    (hc : IsCritical ρ u) : IsCritical (fun x => ρ (refl x)) (rev u) := by
  refine ⟨isIsotone_rev hc.isotone, periodic_rev hc.periodic, ?_, fun σ hσ hσ' => ?_⟩
  · filter_upwards [ae_diff hc.isotone, ae_refl hc.timelike] with x h1 h2
    rw [grad_rev h1.1 h1.2.2]
    simpa [Timelike] using h2
  · refine le_trans (le_of_eq ?_) (hc.firstVar_le _ (isIsotone_rev hσ) (periodic_rev hσ'))
    rw [firstVar, firstVar, lintegral_mass hb.rev.aemeasurable, lintegral_mass hb.aemeasurable,
      ← lintegral_refl]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_diff hc.isotone, ae_refl (ae_diff hc.isotone), ae_diff hσ] with x h1 h2 h3
    have hx' := refl_mem_openSlab h1.1
    rw [refl_refl, grad_rev hx' (by rw [refl_refl]; exact h1.2.1), refl_refl,
      grad_rev h1.1 h3.2.2]
    congr 2
    simp [pair, A, sharp, q]

/-! ### Both sides together -/

/-- **Absolute continuity on the vertical lines and boundary values.** For almost every `y`,
`t ↦ u (t, y)` is the integral of its derivative, from `0` on the lower face to `1` on the upper
face: no atom, no Cantor part, no trace defect. -/
theorem fiber_formula {ρ u : (Fin (d + 1) → ℝ) → ℝ} {m M : ℝ} (hb : HasBounds ρ m M)
    (hcr : IsCritical ρ u) : ∀ᵐ y ∂(volume.restrict (Icc (0 : Fin d → ℝ) 1)),
      IntegrableOn (fun τ => (grad u (pt τ y)).1) (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, u (pt t y) = ∫ τ in (0 : ℝ)..t, (grad u (pt τ y)).1) ∧
      ∫ τ in (0 : ℝ)..1, (grad u (pt τ y)).1 = 1 := by
  filter_upwards [one_sided hb hcr, one_sided hb.rev (hcr.rev hb),
    ae_restrict_of_ae (ae_fiber_of_ae (ae_differentiableAt_of_isotone hcr.isotone))] with y h1 h2 h3
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, u (pt t y) = ∫ τ in (0 : ℝ)..t, (grad u (pt τ y)).1 := by
    intro t ht
    have h4 := h2.2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h5 : 1 - rev u (pt (1 - t) y) = u (pt t y) := by simp [rev, refl_pt]
    rw [h5] at h4
    have h6 := intervalIntegral.integral_comp_sub_left (a := 1 - t) (b := 1)
      (fun τ => (grad u (pt τ y)).1) 1
    rw [sub_self, sub_sub_cancel] at h6
    rw [h4, ← h6]
    refine intervalIntegral.integral_congr_ae ?_
    have h7 : ∀ᵐ τ : ℝ, 1 - τ ∈ Ioo (0 : ℝ) 1 → DifferentiableAt ℝ u (pt (1 - τ) y) :=
      (Measure.measurePreserving_sub_left volume (1 : ℝ)).quasiMeasurePreserving.ae h3
    have h8 : ∀ᵐ τ : ℝ, τ ≠ 1 := by simp [ae_iff]
    filter_upwards [h7, h8] with τ h9 h10 hτ
    rw [uIoc_of_le (by linarith [ht.1])] at hτ
    have h11 : τ < 1 := lt_of_le_of_ne hτ.2 h10
    have h12 : 0 < τ := by linarith [hτ.1, ht.2]
    have hm : pt τ y ∈ openSlab d := ⟨h12, h11⟩
    rw [grad_rev hm (by rw [refl_pt]; exact h9 ⟨by linarith, by linarith⟩), refl_pt]
  refine ⟨h1.1, key, ?_⟩
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have e1 := key _ hh
  have e2 := h1.2 _ hh
  have hi : IntervalIntegrable (fun τ => (grad u (pt τ y)).1) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 h1.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
    (hi.mono_set (by rw [uIcc_of_le hh.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hh.2.le))
    (hi.mono_set (by rw [uIcc_of_le hh.2.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hh.1.le)),
    ← e1, ← e2]
  ring

lemma add_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hp

/-- The combination of the estimates with the weights `t` and `1 - t`. -/
theorem two_sided {ρ u : (Fin (d + 1) → ℝ) → ℝ} {m M p : ℝ} {C : ℝ≥0∞} (hb : HasBounds ρ m M)
    (hcr : IsCritical ρ u) (hp : 1 ≤ p)
    (H : ∀ (ρ s : (Fin (d + 1) → ℝ) → ℝ), Measurable ρ → HasBounds ρ m M → IsCritical ρ s →
      IsReg s → ∫⁻ x in box d, ENNReal.ofReal (wslope s x ^ p) ≤
        C * ∫⁻ x in box d, ENNReal.ofReal (wslope s x)) :
    ∫⁻ x in box d, ENNReal.ofReal ((grad u x).1 ^ p) ≤ ENNReal.ofReal (2 ^ (p - 1)) * C := by
  obtain ⟨ρ', hρ', hae⟩ := id hb.aemeasurable
  obtain ⟨ρ'', hρ'', hae'⟩ := id hb.rev.aemeasurable
  have hrc := hcr.rev hb
  have h1 := H ρ' (reg u) hρ' (hb.congr hae) (hcr.congr hae).reg
    (isReg_reg hcr.isotone hcr.periodic)
  have h2 := H ρ'' (reg (rev u)) hρ'' (hb.rev.congr hae') (hrc.congr hae').reg
    (isReg_reg hrc.isotone hrc.periodic)
  have e1 : ∀ᵐ x ∂(volume.restrict (box d)), x ∈ openSlab d ∧
      wslope (reg u) x = x 0 * (grad u x).1 ∧ 0 < (grad u x).1 := by
    filter_upwards [ae_box (ae_reg hcr.isotone), hcr.timelike] with x hx h3
    refine ⟨hx.1, ?_, h3.fst_pos⟩
    rw [← hx.2.2.2.2, grad_eq _ hx.1]; rfl
  have e2 : ∀ᵐ x ∂(volume.restrict (box d)),
      wslope (reg (rev u)) (refl x) = (1 - x 0) * (grad u x).1 := by
    filter_upwards [ae_refl (ae_box (ae_reg hrc.isotone)), ae_diff hcr.isotone] with x hx h3
    have h4 : wslope (reg (rev u)) (refl x) = refl x 0 * (grad (rev u) (refl x)).1 := by
      rw [← hx.2.2.2.2, grad_eq _ hx.1]; rfl
    rw [h4, grad_rev hx.1 (by rw [refl_refl]; exact h3.2.1), refl_refl]; rfl
  rw [← lintegral_refl, ← lintegral_refl (fun x => ENNReal.ofReal (wslope (reg (rev u)) x)),
    lintegral_congr_ae (e2.mono fun x hx => by simp only [hx] :
      (fun x => ENNReal.ofReal (wslope (reg (rev u)) (refl x) ^ p)) =ᵐ[volume.restrict (box d)]
        fun x => ENNReal.ofReal (((1 - x 0) * (grad u x).1) ^ p)),
    lintegral_congr_ae (e2.mono fun x hx => by simp only [hx] :
      (fun x => ENNReal.ofReal (wslope (reg (rev u)) (refl x))) =ᵐ[volume.restrict (box d)]
        fun x => ENNReal.ofReal ((1 - x 0) * (grad u x).1))] at h2
  have hm : Measurable fun x => ENNReal.ofReal (wslope (reg u) x) :=
    (measurable_wslope _).ennreal_ofReal
  have hmp : Measurable fun x => ENNReal.ofReal (wslope (reg u) x ^ p) :=
    ((measurable_wslope _).pow_const _).ennreal_ofReal
  have hsum : (∫⁻ x in box d, ENNReal.ofReal (wslope (reg u) x)) +
      ∫⁻ x in box d, ENNReal.ofReal ((1 - x 0) * (grad u x).1) ≤ 1 := by
    rw [← lintegral_add_left hm]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_))
      (lintegral_slope_le (isReg_reg hcr.isotone hcr.periodic))
    filter_upwards [e1, ae_box (ae_reg hcr.isotone)] with x hx h3
    have h4 := hx.1.1; have h5 := hx.1.2; have h6 := hx.2.2
    have h7 : fderiv ℝ (reg u) x (e₀ d) = (grad u x).1 := by
      rw [← h3.2.2.2.2, grad_eq _ hx.1]
    rw [hx.2.1, h7, ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (by linarith) h6.le)]
    congr 1; ring
  calc ∫⁻ x in box d, ENNReal.ofReal ((grad u x).1 ^ p)
      ≤ ∫⁻ x in box d, ENNReal.ofReal (2 ^ (p - 1)) * (ENNReal.ofReal (wslope (reg u) x ^ p) +
          ENNReal.ofReal (((1 - x 0) * (grad u x).1) ^ p)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [e1] with x hx
        have h4 := hx.1.1; have h5 := hx.1.2; have h6 := hx.2.2
        have h7 : 0 ≤ 1 - x 0 := by linarith
        rw [hx.2.1, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (grad u x).1 ^ p = (x 0 * (grad u x).1 + (1 - x 0) * (grad u x).1) ^ p := by
              congr 1; ring
          _ ≤ _ := add_rpow_le (by positivity) (by positivity) hp
    _ = ENNReal.ofReal (2 ^ (p - 1)) * ((∫⁻ x in box d, ENNReal.ofReal (wslope (reg u) x ^ p)) +
          ∫⁻ x in box d, ENNReal.ofReal (((1 - x 0) * (grad u x).1) ^ p)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmp]
    _ ≤ ENNReal.ofReal (2 ^ (p - 1)) * (C * ((∫⁻ x in box d, ENNReal.ofReal (wslope (reg u) x)) +
          ∫⁻ x in box d, ENNReal.ofReal ((1 - x 0) * (grad u x).1))) := by
        rw [mul_add C]; gcongr
    _ ≤ ENNReal.ofReal (2 ^ (p - 1)) * (C * 1) := by gcongr
    _ = _ := by rw [mul_one]

end EntropicTime.Sobolev
