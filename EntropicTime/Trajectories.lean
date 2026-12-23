module

public import EntropicTime.Defs
public import Mathlib
public import EntropicTime.Duality

/-!
# Calibration by trajectories

A probability `μ` on the slab `[0, 1] × ℝ ^ d` is *foliated by trajectories of `A p`* if it is the
image of `α ⊗ ds` under a map `Γ (ω, s)` such that, for almost every label `ω`, the curve
`s ↦ Γ (ω, s)` is increasing for the causal order (it may jump) and has the derivative
`A (p (Γ (ω, s)))` for almost every `s`. If `p = du`, the parameter `s` is the value of `u` along the
curve: the mass spends equal times at equal values of `u`.

For such a measure *every* isotone function `σ` with values in `[0, 1]`, continuous or not, has
`∫ dσ (A p) dμ ≤ 1`, hence `∫ F(dσ) dμ ≤ ∫ F(p) dμ`. No regularity, no trace and no integration by
parts is needed: along each curve `σ` is a monotone function with values in `[0, 1]`.
This is the sufficient direction of Theorem 7.10(iv) of the article, for currents given by their trajectories. The
curves are allowed to have causal jumps (along null segments in the examples); these jumps are the defect of the current.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EntropicTime

variable {d : ℕ}

/-- The differential of an isotone function lies in the closed future cone (at a point where `σ` is
not differentiable, `grad σ x` is `0` by convention). -/
lemma IsIsotone.causal_grad {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) {x : Fin (d + 1) → ℝ}
    (hx : x 0 ∈ Ioo (0 : ℝ) 1) : Causal (grad σ x) := by
  have hxs : x ∈ slab d := ⟨hx.1.le, hx.2.le⟩
  by_cases hdiff : DifferentiableWithinAt ℝ σ (slab d) x
  swap
  · have : grad σ x = 0 := by
      ext <;> simp [grad, fderivWithin_zero_of_not_differentiableWithinAt hdiff]
    simp [this, Causal]
  have key : ∀ Y : ℝ × EuclideanSpace ℝ (Fin d), Causal Y → 0 ≤ pair (grad σ x) Y := by
    intro Y hY
    have hd : HasFDerivAt σ (fderivWithin ℝ σ (slab d) x) x :=
      hdiff.hasFDerivWithinAt.hasFDerivAt (slab_mem_nhds hx)
    have hl : HasDerivAt (fun s : ℝ => x + s • unsplit Y) (unsplit Y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unsplit Y)).const_add x
    have h1 : HasDerivAt (fun s : ℝ => σ (x + s • unsplit Y)) (pair (grad σ x) Y) 0 := by
      have hd' : HasFDerivAt σ (fderivWithin ℝ σ (slab d) x) (x + (0 : ℝ) • unsplit Y) := by
        simpa using hd
      have := hd'.comp_hasDerivAt (0 : ℝ) hl
      rwa [fderivWithin_eq_pair, split_unsplit] at this
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ s⁻¹ • (σ (x + (0 + s) • unsplit Y) -
        σ (x + (0 : ℝ) • unsplit Y)) := by
      have hc : ContinuousAt (fun s : ℝ => x + s • unsplit Y) 0 := hl.continuousAt
      have h2 := hc.preimage_mem_nhds (by simpa using slab_mem_nhds hx)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with s hs hs'
      have hs0 : (0 : ℝ) < s := hs
      refine smul_nonneg (inv_pos.2 hs0).le (sub_nonneg.2 ?_)
      rw [zero_add, zero_smul, add_zero]
      refine hσ.isotone x hxs _ hs' ?_
      rw [CausalLE, add_sub_cancel_left, split_smul, split_unsplit]
      simp only [Causal, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hs0,
        smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hY hs0.le
    exact ge_of_tendsto ((hasDerivAt_iff_tendsto_slope_zero.1 h1).mono_left
      (nhdsWithin_mono _ fun s hs => ne_of_gt hs)) hev
  by_cases h0 : (grad σ x).2 = 0
  · have := key (1, 0) (by simp [Causal])
    simpa [Causal, h0, pair] using this
  · have hn : 0 < ‖(grad σ x).2‖ := norm_pos_iff.2 h0
    have := key (1, -(‖(grad σ x).2‖⁻¹ • (grad σ x).2)) (by
      simp [Causal, norm_smul, hn.ne'])
    simp only [pair, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq] at this
    have h2 : ‖(grad σ x).2‖⁻¹ * ‖(grad σ x).2‖ ^ 2 = ‖(grad σ x).2‖ := by field_simp
    rw [h2] at this
    unfold Causal; linarith

/-- The probability `μ` is foliated by the trajectories of the field `A p`, with labels in the
probability space `(Ω, α)`. The definition allows any `μ`, but the entropy of `μ` has the meaning of the
article only when `μ` is absolutely continuous, because `grad σ` is the pointwise differential. -/
structure IsFoliated {Ω : Type*} [MeasurableSpace Ω] (μ : Measure (Fin (d + 1) → ℝ))
    (p : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)) (α : Measure Ω)
    (Γ : Ω × ℝ → (Fin (d + 1) → ℝ)) : Prop where
  measurable : Measurable Γ
  map_eq : Measure.map Γ (α.prod (volume.restrict (Ioo (0 : ℝ) 1))) = μ
  interior : ∀ᵐ ω ∂α, ∀ s ∈ Ioo (0 : ℝ) 1, Γ (ω, s) 0 ∈ Ioo (0 : ℝ) 1
  causal : ∀ᵐ ω ∂α, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Ioo (0 : ℝ) 1, s ≤ s' →
    CausalLE (Γ (ω, s)) (Γ (ω, s'))
  deriv : ∀ᵐ ω ∂α, ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)),
    HasDerivAt (fun s => Γ (ω, s)) (unsplit (A (p (Γ (ω, s))))) s

lemma measurableSet_openSlab : MeasurableSet (openSlab d) := isOpen_openSlab.measurableSet

/-- The differential, set to `0` on the faces, is measurable for every function. -/
lemma measurable_grad_indicator (σ : (Fin (d + 1) → ℝ) → ℝ) :
    Measurable ((openSlab d).indicator (grad σ)) := by
  have h : (openSlab d).indicator (grad σ) = (openSlab d).indicator (fun x =>
      ((fderiv ℝ σ x (Pi.single 0 1),
        WithLp.toLp 2 fun i : Fin d => fderiv ℝ σ x (Pi.single i.succ 1)) :
          ℝ × EuclideanSpace ℝ (Fin d))) := by
    refine Set.indicator_congr fun x hx => ?_
    simp only [grad, fderivWithin_of_mem_nhds (slab_mem_nhds hx)]
  rw [h]
  refine Measurable.indicator ?_ measurableSet_openSlab
  refine (measurable_fderiv_apply_const ℝ σ _).prodMk ?_
  have h2 : Measurable fun x => fun i : Fin d => fderiv ℝ σ x (Pi.single i.succ 1) :=
    Measurable.of_eval fun i => measurable_fderiv_apply_const ℝ σ _
  exact (PiLp.continuous_toLp 2 _).measurable.comp h2

/-- A monotone function on `(0, 1)` with values in `[0, 1]` has `∫ f' ≤ 1`. -/
lemma lintegral_deriv_le_one {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo 0 1))
    (h01 : ∀ s ∈ Ioo (0 : ℝ) 1, f s ∈ Icc (0 : ℝ) 1) :
    ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (deriv f s) ≤ 1 := by
  set S := Ioo (0 : ℝ) 1 ∩ {s | DifferentiableAt ℝ f s} with hS
  have hSm : MeasurableSet S := measurableSet_Ioo.inter (measurableSet_of_differentiableAt ℝ f)
  have h1 : ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (deriv f s) =
      ∫⁻ s in S, ENNReal.ofReal (deriv f s) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator hSm]
    congr 1; ext s
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · by_cases hd : DifferentiableAt ℝ f s
      · rw [indicator_of_mem hs, indicator_of_mem (show s ∈ S from ⟨hs, hd⟩)]
      · rw [indicator_of_mem hs, indicator_of_notMem (fun h : s ∈ S => hd h.2),
          deriv_zero_of_not_differentiableAt hd, ENNReal.ofReal_zero]
    · rw [indicator_of_notMem hs, indicator_of_notMem (fun h : s ∈ S => hs h.1)]
  rw [h1, lintegral_deriv_eq_volume_image_of_monotoneOn hSm
    (fun s hs => hs.2.hasDerivAt.hasDerivWithinAt) (hf.mono inter_subset_left)]
  calc volume (f '' S) ≤ volume (Icc (0 : ℝ) 1) := measure_mono (by
        rintro _ ⟨s, hs, rfl⟩; exact h01 s hs.1)
    _ = 1 := by simp

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure (Fin (d + 1) → ℝ)}
  {p : (Fin (d + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)} {α : Measure Ω}
  {Γ : Ω × ℝ → (Fin (d + 1) → ℝ)}

lemma IsFoliated.ae_interior [SFinite α] (h : IsFoliated μ p α Γ) :
    ∀ᵐ x ∂μ, x ∈ openSlab d := by
  rw [← h.map_eq]
  refine (ae_map_iff (p := fun x => x ∈ openSlab d) h.measurable.aemeasurable
    measurableSet_openSlab).2 ?_
  refine (Measure.ae_prod_iff_ae_ae (p := fun z => Γ z ∈ openSlab d)
    (h.measurable measurableSet_openSlab)).2 ?_
  filter_upwards [h.interior] with ω hω
  exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hω)

lemma IsFoliated.isProbabilityMeasure [IsProbabilityMeasure α] (h : IsFoliated μ p α Γ) :
    IsProbabilityMeasure μ := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  rw [← h.map_eq]
  refine ⟨?_⟩
  rw [Measure.map_apply h.measurable MeasurableSet.univ, preimage_univ]
  exact measure_univ

/-- **The first variation inequality for all isotone functions.** -/
theorem IsFoliated.firstVar_le_one [IsProbabilityMeasure α] (h : IsFoliated μ p α Γ)
    (hp : Measurable p) {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) :
    firstVar μ p (grad σ) ≤ 1 := by
  set P : (Fin (d + 1) → ℝ) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (pair ((openSlab d).indicator (grad σ) x) (A (p x))) with hP
  have hA : Measurable fun x => A (p x) := by
    have h1 : Continuous (sharp : ℝ × EuclideanSpace ℝ (Fin d) → _) := by unfold sharp; fun_prop
    exact (continuous_q.measurable.comp hp).inv.smul (h1.measurable.comp hp)
  have hPm : Measurable P := by
    have : Continuous fun z : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) =>
      pair z.1 z.2 := by unfold pair; fun_prop
    exact (this.measurable.comp ((measurable_grad_indicator σ).prodMk hA)).ennreal_ofReal
  have h1 : firstVar μ p (grad σ) = ∫⁻ x, P x ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [h.ae_interior] with x hx
    simp only [hP, indicator_of_mem hx]
  rw [h1, ← h.map_eq, lintegral_map hPm h.measurable,
    lintegral_prod (fun z => P (Γ z)) (hPm.comp h.measurable).aemeasurable]
  calc _ ≤ ∫⁻ _, 1 ∂α := ?_
    _ = 1 := by simp
  refine lintegral_mono_ae ?_
  filter_upwards [h.interior, h.causal, h.deriv] with ω hi hc hd
  have hin : ∀ s ∈ Ioo (0 : ℝ) 1, Γ (ω, s) ∈ slab d := fun s hs => ⟨(hi s hs).1.le, (hi s hs).2.le⟩
  refine le_trans (lintegral_mono_ae ?_) (lintegral_deriv_le_one (f := fun s => σ (Γ (ω, s)))
    (fun s hs s' hs' hss => hσ.isotone _ (hin s hs) _ (hin s' hs') (hc s hs s' hs' hss))
    (fun s hs => hσ.mem_Icc _ (hin s hs)))
  filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with s hs hs01
  have hx : Γ (ω, s) ∈ openSlab d := hi s hs01
  simp only [hP, indicator_of_mem hx]
  by_cases hdiff : DifferentiableWithinAt ℝ σ (slab d) (Γ (ω, s))
  · have h2 := (hdiff.hasFDerivWithinAt.hasFDerivAt (slab_mem_nhds hx)).comp_hasDerivAt s hs
    rw [fderivWithin_eq_pair, split_unsplit] at h2
    exact (congrArg ENNReal.ofReal h2.deriv.symm).le
  · have : grad σ (Γ (ω, s)) = 0 := by
      ext <;> simp [grad, fderivWithin_zero_of_not_differentiableWithinAt hdiff]
    simp [this, pair]

/-- **Calibration by trajectories.** Let `μ` be foliated by the trajectories of `A p`, with `p`
timelike and `F p` integrable. Every isotone `σ` with values in `[0, 1]` satisfies
`∫ F(dσ) dμ ≤ ∫ F(p) dμ`, with equality if and only if `dσ = p` almost everywhere for `μ`.
In particular, if `p = du` for an isotone `u`, then `u` maximizes the entropy among all isotone
functions. -/
theorem IsFoliated.calibration [IsProbabilityMeasure α] (h : IsFoliated μ p α Γ)
    (hp : Measurable p) (ht : ∀ᵐ x ∂μ, Timelike (p x))
    (hpi : Integrable (fun x => 1 / 2 * Real.log (q (p x))) μ)
    {σ : (Fin (d + 1) → ℝ) → ℝ} (hσ : IsIsotone σ) :
    entropy μ (grad σ) ≤ entropy μ p ∧
      (entropy μ (grad σ) = entropy μ p ↔ grad σ =ᵐ[μ] p) := by
  have := h.isProbabilityMeasure
  have hm : AEStronglyMeasurable (grad σ) μ := by
    refine ((measurable_grad_indicator σ).aestronglyMeasurable (μ := μ)).congr ?_
    filter_upwards [h.ae_interior] with x hx
    exact indicator_of_mem hx _
  refine EntropicTime.calibration hp.aestronglyMeasurable hm ht hpi ?_ (h.firstVar_le_one hp hσ)
  filter_upwards [h.ae_interior] with x hx
  exact hσ.causal_grad hx

end

end EntropicTime
